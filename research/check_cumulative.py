"""Independent direct gcd scan and exact rational checks for CumulativeEscape."""
from fractions import Fraction
from math import gcd, prod

primes = [p for p in range(2, 251) if all(p % i for i in range(2,p))]
def scan(n, D):
    out = [0]
    for a in range(1, D+1):
        if all(gcd(n-a, n-b)==1 for b in out):
            out.append(a)
    return set(out)

def rough(n, a):
    return all((n-a)%p for p in primes if p<=a)

def check(n,D,s,L):
    A = scan(n,D)
    E = [p for p in primes if p<=D and (n-s)%p]
    R = {a for a in range(s+1,D+1) if rough(n,a)}
    assert R <= A
    assert sum(Fraction(1,a) for a in R) <= 2**len(E)
    if s in A or any(p>L for p in E):
        return 0
    k = prod(E)
    owners = set()
    for p in primes:
        if p<=max(s,k,L) or s+k*p>D:
            continue
        rows = [a for a in A if (n-a)%p==0]
        assert len(rows)==1
        a, = rows
        assert s<a<=s+k*p and a not in R and a not in owners
        owners.add(a)
    return len(owners)

def extend(seed,Z,s,D):
    x,m = 0,1
    for p in primes:
        if p>D:
            break
        while (x-(seed if p<=Z else s))%p:
            x+=m
        m*=p
    return x+m

hits = 0
for N in range(11,101):
    A = scan(N,10)
    for s in range(2,11):
        if s in A:
            continue
        n = extend(N,10,s,250)
        assert scan(n,10)==A
        hits += check(n,250,s,10)
assert hits>100
# Removing rejection fails at the selected centre 1.
n = extend(1,0,1,31)
assert scan(n,31)=={0,1,2}
# Removing the multiplier fails even with just one exception.
n = extend(4,3,2,50)
assert 2 not in scan(n,50) and 7 not in scan(n,50) and 17 in scan(n,50)
print("Distinct proper owners checked", hits)
