from math import gcd

def scan(n):
    picks, eligible = [], []
    for a in range(1,n):
        if gcd(a,n) > 1:
            continue
        def clear(rows):
            return all(gcd(n-a,n-b)==1 for b in rows)
        actual, first = clear(picks), clear(eligible)
        if actual:
            picks.append(a)
        eligible.append(a)
        yield a,actual,first

primes = [p for p in range(2,601) if all(p%d for d in range(2,p))]
sharp = []
for n in range(2,601):
    for a,actual,first in scan(n):
        assert not first or actual
        if actual and not first:
            free = [p for p in primes if p<=a and n%p]
            assert len(free)>=3
            if len(free)==3:
                sharp.append((n,a,free))
print(sharp[:3])
assert sharp

def rough(n,a):
    return all((n-a)%p for p in primes if p<=a)

def build(p,q):
    # Independent CRT by progressively fixing one residue at a time.
    n, step = 0, 1
    for r in primes:
        if r>p*q:
            break
        x = q if r==p else p*p if r==q else 0
        while (n-x)%r:
            n += step
        step *= r
    return n+step

from itertools import takewhile
pairs = 0
for p in primes:
    for q in primes:
        if not 3<=p<q<p*p or p*q>600:
            continue
        n = build(p,q)
        assert [a for a in range(1,p*q+1) if rough(n,a)] == [1,p,p*q]
        rows = takewhile(lambda t:t[0]<=p*p,scan(n))
        assert any(a>p and actual for a,actual,_ in rows)
        pairs += 1
print("CRT pairs",pairs)
assert [a for a,actual,_ in scan(100) if actual and a<=9]==[1,3,9]
assert [a for a in range(1,10) if rough(100,a)]==[1,3]
n = build(3,11)
assert rough(n,9) and 3<9<33
print("Beyond the square, (3,11) leaves offset 9 rough at",n)
