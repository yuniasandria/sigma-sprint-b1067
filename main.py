# Sigma sprint: small-factor strip, deterministic Miller-Rabin, CRT-packed Pollard-Brent.
import os
from math import gcd, isqrt
from pathlib import Path

def _primes_upto(limit):
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, isqrt(limit) + 1):
        if sieve[i]:
            sieve[i * i::i] = b"\x00" * len(sieve[i * i::i])
    return [i for i in range(limit + 1) if sieve[i]]

_SMALL = _primes_upto(1000)
_PRIMORIAL = 1
for _p in _SMALL:
    _PRIMORIAL *= _p
_MR_BASES = (2, 325, 9375, 28178, 450775, 9780504, 1795265022)

def is_prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in _MR_BASES:
        a %= n
        if a == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True

def _strip_small(n, fac):
    while n > 1:
        g = gcd(n, _PRIMORIAL)
        if g == 1:
            break
        for p in _SMALL:
            if p * p > g and g > 1 and n % g != 0:
                break
            while g % p == 0:
                e = 0
                while n % p == 0:
                    n //= p
                    e += 1
                fac[p] = fac.get(p, 0) + e
                while g % p == 0:
                    g //= p
            if g == 1:
                break
        if g > 1:
            # g is prime here (all its small factors were removed above)
            e = 0
            while n % g == 0:
                n //= g
                e += 1
            fac[g] = fac.get(g, 0) + e
    return n

def _brent_plain(n, c=1, start=2):
    if n % 2 == 0:
        return 2
    _gcd = gcd
    y, r, q, g = start % n, 1, 1, 1
    while g == 1:
        x = y
        for _ in range(r):
            y = (y * y + c) % n
        k = 0
        while k < r and g == 1:
            ys = y
            for _ in range(min(128, r - k)):
                y = (y * y + c) % n
                q = q * abs(x - y) % n
            g = _gcd(q, n)
            k += 128
        r <<= 1
        if r > (1 << 24):
            return None
    if g == n:
        while True:
            ys = (ys * ys + c) % n
            g = _gcd(abs(x - ys), n)
            if g > 1:
                break
    return g if 1 < g < n else None

def _packed_round(chunk, c, start):
    """One Brent run modulo the product of chunk; returns {index: factor}."""
    _gcd = gcd
    mod = 1
    for n in chunk:
        mod *= n
    y, r, q, g = start % mod, 1, 1, 1
    ys = y
    x = y
    while g == 1:
        x = y
        for _ in range(r):
            y = (y * y + c) % mod
        k = 0
        while k < r and g == 1:
            ys = y
            for _ in range(min(128, r - k)):
                y = (y * y + c) % mod
                q = q * abs(x - y) % mod
            g = _gcd(q, mod)
            k += 128
        r <<= 1
        if r > (1 << 22):
            return {}
    found = {}
    if g == mod:
        # backtrack the last block one step at a time to isolate factors
        for _ in range(256):
            ys = (ys * ys + c) % mod
            gg = _gcd(abs(x - ys), mod)
            if gg > 1:
                for i, n in enumerate(chunk):
                    gi = _gcd(gg, n)
                    if 1 < gi < n:
                        found[i] = gi
                if found:
                    return found
        return {}
    for i, n in enumerate(chunk):
        gi = _gcd(g, n)
        if 1 < gi < n:
            found[i] = gi
    return found

def _factor_into(n, fac):
    """Factor n completely into fac (plain path for subfactors)."""
    stack = [n]
    while stack:
        m = stack.pop()
        if m == 1:
            continue
        m = _strip_small(m, fac)
        if m == 1:
            continue
        if is_prime(m):
            fac[m] = fac.get(m, 0) + 1
            continue
        root = isqrt(m)
        if root * root == m:
            stack.append(root)
            stack.append(root)
            continue
        f = None
        for c in (1, 2, 3, 5, 7, 11):
            f = _brent_plain(m, c=c, start=2 + c)
            if f:
                break
        if not f:
            fac[m] = fac.get(m, 0) + 1
            continue
        stack.append(f)
        stack.append(m // f)

def solve_batch(nums):
    facs = [dict() for _ in nums]
    hard = []  # (index, remaining composite)
    for i, n in enumerate(nums):
        if n <= 1:
            continue
        m = _strip_small(n, facs[i])
        if m == 1:
            continue
        if is_prime(m):
            facs[i][m] = facs[i].get(m, 0) + 1
            continue
        root = isqrt(m)
        if root * root == m:
            _factor_into(root, facs[i])
            _factor_into(root, facs[i])
            continue
        hard.append((i, m))
    # CRT-pack hard composites into chunks of at most 128 bits: pairs of
    # 62-bit semiprimes share one Brent sequence modulo their product, and
    # the first collision modulo either hidden factor ends the round early,
    # so a pair costs little more than one plain Brent run. Wider chunks
    # measured slower (big-modulus multiplication eats the saving).
    chunks, cur, bits = [], [], 0
    for item in hard:
        b = item[1].bit_length()
        if cur and bits + b > 128:
            chunks.append(cur)
            cur, bits = [], 0
        cur.append(item)
        bits += b
    if cur:
        chunks.append(cur)
    for chunk in chunks:
        pending = list(chunk)
        seen = set()
        attempt = 0
        while pending and attempt < 6:
            attempt += 1
            vals = [m for _, m in pending]
            found = _packed_round(vals, c=5 if attempt == 1 else 5 + 2 * attempt,
                                  start=2 + attempt)
            if not found:
                break
            nxt = []
            for j, (idx, m) in enumerate(pending):
                f = found.get(j)
                if f and 1 < f < m and (idx, m) not in seen:
                    seen.add((idx, m))
                    _factor_into(f, facs[idx])
                    _factor_into(m // f, facs[idx])
                else:
                    nxt.append((idx, m))
            if len(nxt) == len(pending):
                break
            pending = nxt
        for idx, m in pending:
            _factor_into(m, facs[idx])
    out = []
    for n, fac in zip(nums, facs):
        if n <= 1:
            out.append(1 if n == 1 else 0)
            continue
        sigma = 1
        for p, e in fac.items():
            sigma *= (pow(p, e + 1) - 1) // (p - 1)
        out.append(sigma)
    return out

def _parse(text):
    vals = [int(t) for t in text.split()]
    if not vals:
        return []
    if len(vals) >= 2 and vals[0] == len(vals) - 1:
        return vals[1:]
    if len(vals) >= 2 and 0 < vals[0] < len(vals):
        return vals[1:1 + vals[0]]
    return vals

def main():
    in_dir = None
    for cand in (os.environ.get("MAKEFUN_INPUT_DIR"), os.environ.get("INPUT_DIR"),
                 "/input", "input"):
        if cand and Path(cand).is_dir():
            in_dir = Path(cand)
            break
    files = sorted(in_dir.glob("*.in")) if in_dir else []
    entry_in = os.environ.get("ENTRY_IN")
    if entry_in and Path(entry_in).is_file():
        files = [Path(entry_in)]
    out_dir = None
    for cand in (os.environ.get("MAKEFUN_OUTPUT_DIR"), os.environ.get("OUTPUT_DIR"),
                 "/output", "output"):
        if cand:
            out_dir = Path(cand)
            break
    if not files:
        import sys
        nums = _parse(sys.stdin.read())
        sys.stdout.write("\n".join(str(s) for s in solve_batch(nums)) + "\n")
        return
    for f in files:
        nums = _parse(f.read_text())
        text = "\n".join(str(s) for s in solve_batch(nums)) + "\n"
        out_dir.mkdir(parents=True, exist_ok=True)
        (out_dir / (f.stem + ".out")).write_text(text)
        entry_out = os.environ.get("ENTRY_OUT")
        if entry_out:
            p = Path(entry_out)
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(text)

if __name__ == "__main__":
    main()
