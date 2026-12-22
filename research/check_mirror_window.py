"""Test the shared set and tight endpoint conventions by direct enumeration."""
from fractions import Fraction
from math import isqrt


def least(m):
    return next((p for p in range(2, isqrt(m)+1) if m%p == 0), m)


def cutoff(n):
    L = 0
    while 8**(L+1) <= n:
        L += 1
    return L


def check(ok):
    if not ok:
        raise ValueError('window identity failed')


N = 1024
pr = [least(m) for m in range(N+1)]
windows = points = 0
mutant = None
for t in range(1, N+1):
    L = cutoff(t)
    U = [m for m in range(1,t) if t-m>L and (m==1 or pr[m]>t-m)]
    S = [m for m in U if t-m>2*L]
    check(sum(Fraction(1,t-m) for m in U if t-m<=2*L) <= 1)
    for r in range(L//2+1):
        for d in range(1,L-2*r+1):
            for x in range(d):
                c = t-r-(t-r-x)%d
                check(c%d == x and t-L<=c-r<=c+r<=t)
                windows += 1
                for j in range(-r,r+1):
                    n = c+j
                    check(all(cutoff(n)<n-m<=t-m and (m==1 or pr[m]>n-m) for m in S))
                    points += 1
    if L and not mutant:
        mutant = next(((t,m,t-L) for m in U if t-L-m<=cutoff(t-L)),None)
check(mutant is not None)
print(windows, 'windows,', points, 'points, rejected untrimmed donor', mutant)
