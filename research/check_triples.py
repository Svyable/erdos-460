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
