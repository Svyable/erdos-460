"""Independent exact controls for the affine sieve and the primorial gap."""
from fractions import Fraction as F
from math import prod, gcd, isqrt


def prime(p):
    return p >= 2 and all(p % q for q in range(2, isqrt(p)+1))


def rough(m, a):
    return all(m % p for p in primes if p <= a)


def check(ok):
    if not ok:
        raise ValueError("arithmetic identity failed")


primes = [p for p in range(2, 257) if prime(p)]
bounds = splits = gaps = lifts = 0
for A in (1, 2, 6, 10, 30):
    s = [p for p in primes if p <= 13 and A % p]
    for B in (0, 1, 3, 5, 17, 221):
        for H in (0, 1, 2, 7, 23, 100, 1024):
            row = [B+A*i for i in range(H)]
            for d in (1, 17, 19, 17*19):
                T = [m for m in row if m % d == 0]
                density = cost = F(1)
                for j,p in enumerate(s, 1):
                    hit = [m for m in row if m % (d*p) == 0 and all(m % q for q in s[:j-1])]
                    U = [m for m in T if m % p]
                    check(len(T) == len(U)+len(hit))
                    splits += 1
                    T = U
                    density *= F(p-1,p)
                    cost *= 1+F(2,p)
                    for depth in range(6):
                        check(abs(len(T)-F(H,d)*density) <= F(H,d)*cost/2**depth+(j+1)**depth)
                        bounds += 1
# Dropping coprimality invalidates the complete-period step.
check(sum((6*i)%3 == 0 for i in range(12)) != 12//3)
for z in range(3,10):
    P = prod(p for p in primes if p <= z)
    H = 2**z
    for i in range(H):
        n = (H+i)*P
        check(n < 8**(z+1))
        for a in range(2,z+1):
            check(not rough(n-a,a))
            gaps += 1
        for a in range(z+1,min(128,n)):
            check(rough(n-a,a) == (gcd(a,P)==1 and all((n-a)%p for p in primes if z<p<=a)))
            lifts += 1
# The same height and empty prefix do not determine the tail.
def mass(n,z):
    return sum((F(1,a) for a in range(z+1,n) if rough(n-a,a)),F(0))
check(mass(48,3) != mass(54,3))
print(bounds, "sieve bounds,", splits, "splits,", gaps, "blocked offsets,", lifts, "two-stage tests")
