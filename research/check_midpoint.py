"""Exact arithmetic tests for support, reflection and the scale sum."""
from fractions import Fraction
from math import isqrt


def check(ok):
    if not ok:
        raise ValueError('midpoint check failed')


cases = 0
for J in range(1,5):
    for q in range(1,5):
        for extra in (0,1,3):
            B = (4*J*q+2)**2+extra
            n = 4**J*B
            total = 0
            for j in range(J):
                D = 4**j*B
                u = isqrt(D)
                for h in (D,2*D,3*D):
                    left = set(range(n-h-u,n-h))
                    right = set(range(n+h-u,n+h))
                    reflected = {2*n-m for m in right}
                    check(min(right)>n and max(right)<2*n)
                    check(left.isdisjoint(reflected))
                    whole = set(range(n-h-u,n-h+u+1))
                    check(whole == left | reflected | {n-h})
                    mass = sum(Fraction(1,n-m) for m in whole)
                    check(J*q*mass<=1)
                    cases += 1
                    if h == D:
                        total += mass
            check(q*total<=1)
# Removing the width bound allows almost the entire displacement.
check(sum(Fraction(1,d) for d in range(1,36))>1)
print(cases, "full midpoint corridors, unrestricted width rejected")
