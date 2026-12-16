"""Exact rational checks; no asymptotic or priority claim."""
from fractions import Fraction
from functools import lru_cache
from math import isqrt

prime = [p for p in range(2, 180)
         if all(p % d for d in range(2, isqrt(p) + 1))]

@lru_cache(None)
def rough(n):
    return {m: Fraction(1, n-m) for m in range(1, n)
            if all(m % p for p in prime if p <= n-m)}

count = 0
for n in range(81):
    for h in range(31):
        old, now = rough(n), rough(n+h)
        B = sum(w for m, w in now.items() if m >= n)
        for A in (0, 1, 2, 3, 5, 9, 16, 30, h, n):
            U = sum(w for m, w in old.items() if n-m <= A)
            L = sum(old.values()) - U
            a = Fraction(A, A+h) if A+h else 0
            if sum(now.values()) > B+a*U+L:
                raise ValueError((n,h,A))
            if h == A and A > 0 and 2*(sum(now.values())-B)-sum(old.values()) > L:
                raise ValueError(("inverse",n,h,A))
            count += 1

for h in range(1, 100):
    old, now = rough(2), rough(2+h)
    B = sum(w for m, w in now.items() if m >= 2)
    if sum(now.values()) - B != Fraction(1,h+1)*sum(old.values()):
        raise ValueError(("sharp control",h))
print(f"{count} shift/cutoff checks and 99 sharp controls passed")
