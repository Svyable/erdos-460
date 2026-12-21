"""Exhaust the common envelope and look for sharp boundary examples."""
from fractions import Fraction
from math import isqrt, lcm

def least(m):
    return next((p for p in range(2, isqrt(m)+1) if m%p == 0), m)

def check():
    tested = 0
    for n in range(1, 1025):
        hits = []
        for a in range(1,n):
            p = least(n-a)
            if p >= 5 and p*p <= a and p*(p+1) <= n-a:
                hits.append((a,p))
        for threshold in (5,7,11,13,17,19):
            xs = [a for a,p in hits if threshold <= p]
            slots = [threshold**2 + 6*(i//2) + 2*(i%2) for i in range(len(xs))]
            assert all(b <= a <= n-threshold*(threshold+1) for a,b in zip(xs,slots))
            assert sum(Fraction(1,a) for a in xs) <= sum(Fraction(1,b) for b in slots)
            tested += len(xs)
    print('charges',tested)
    count = 0
    for D in range(1,301):
        base = lcm(*(i for i in range(1,D+1) if i%3))
        for n in (base*301,base*302):
            for a in range(1,D+1):
                p = next((i for i in range(2,a+1) if (n-a)%i == 0),a+1)
                if 5 <= p <= a and p*p <= a < p**3:
                    assert a%p == 0
                    q = a//p
                    while q%3 == 0:
                        q //= 3
                    assert q == 1 or (q >= p and least(q) == q)
                    count += 1
    print('wheel square to cube',count)

if __name__ == '__main__':
    check()
