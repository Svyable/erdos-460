from fractions import Fraction
from math import isqrt
from collections import Counter


def primes_upto(n):
    return [p for p in range(2, n + 1)
            if all(p % d for d in range(2, isqrt(p) + 1))]


def check(limit=1000):
    ps = primes_upto(limit)
    semis = [(p*q,p,q) for i,p in enumerate(ps) for q in ps[i+1:] if p*q < limit]
    count = 0
    for n in range(2, limit+1):
        D = isqrt(n)
        es = [(p,q) for m,p,q in semis if n-D <= m < n]
        degrees = Counter(v for e in es for v in e)
        assert all(degrees[p] == 1 or degrees[q] == 1 for p,q in es), (n, es)
        count += len(es)
    w = [Fraction(1,30-m) for m in (6,10,15)]
    assert sum(w)/2 - max(w) == Fraction(1,80)
    assert max(w) == Fraction(1,15)
    assert sum(w)/2 == Fraction(19,240)
    assert all(16-10 <= m < 16 for m in (6,10,15))
    assert 6**2 <= 37 and all(37-6 <= m < 37 for m in (33,34,36))
    assert 36 % 2 == 34 % 2 == 36 % 3 == 33 % 3 == 0
    print(f'PASS: n=2..{limit}; {count} short-window edges; three exact boundary cases')

if __name__ == '__main__':
    check()
