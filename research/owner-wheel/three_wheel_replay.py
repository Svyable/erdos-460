"""Independent strict-offset replay for the extra anchored 3-wheel supply.

Only the Lean theorem proves the general statement. This script falsifies
bad formulations against a separate gcd-prefix implementation.
"""
from functools import lru_cache
from math import gcd, isqrt

@lru_cache(None)
def prime_factors(m):
    assert m > 0
    out = []
    p = 2
    while p*p <= m:
        if m % p == 0:
            out.append(p)
            while m % p == 0:
                m //= p
        p += 1 if p == 2 else 2
    if m > 1:
        out.append(m)
    return tuple(out)

def need(pred, *data):
    if not pred:
        raise AssertionError(data)

def replay(n, stop, direct=True):
    claimed = {p: 0 for p in prime_factors(n)}
    selected = [0]
    supplied = extra = 0
    for a in range(1, min(stop + 1, n)):
        factors = prime_factors(n-a)
        accepted = all(p not in claimed for p in factors)
        if direct:
            need(accepted == all(gcd(n-a, n-b) == 1 for b in selected),
                 "prefix disagreement", n, a, factors)
        if n % 6 == 0 and a >= 8 and gcd(n, a) == 1:
            quarter = all(a < 4*p for p in factors)
            mask = all((a+p) % 3 == 0 for p in factors if 2*p <= a)
            if quarter and mask:
                supplied += 1
                need(accepted, "three-wheel forcing failed", n, a, factors)
                if any(2*p <= a for p in factors):
                    extra += 1
        if accepted:
            selected.append(a)
            for p in factors:
                need(p not in claimed, "double owner", n, a, p)
                claimed[p] = a
    return selected, supplied, extra

if __name__ == "__main__":
    supplied = extra = 0
    for n in range(6, 2401, 6):
        _, s, e = replay(n, min(n - 1, 180), True)
        supplied += s
        extra += e
    for n in (30030, 510510, 9699690):
        selected, s, e = replay(n, isqrt(n - 1), n <= 30030)
        supplied += s
        extra += e
        if n == 30030:
            need(61 in selected, "missing first large primorial witness")
            need(prime_factors(n-61) == (23, 1303), "factorization")
            need(gcd(n, 15) != 1 and gcd(n, 38) != 1, "predecessors")
    s18, _, _ = replay(18, 13)
    s36, _, _ = replay(36, 11)
    s42, _, _ = replay(42, 17)
    need(13 in s18, "small forcing witness")
    need(11 not in s36, "mask is not optional")
    need(17 in s42, "mask is sufficient but not necessary")
    need(extra > 0 and supplied > extra, supplied, extra)
    print(f"3-wheel replay passed: {supplied} supplied, {extra} beyond half-rough")
