from fractions import Fraction
from math import isqrt

N = 2048
lp = list(range(N + 1))
for p in range(2, isqrt(N) + 1):
    if lp[p] == p:
        for j in range(p*p, N+1, p):
            lp[j] = min(lp[j], p)
lp[1] = N + 1
primes = [p for p in range(2, N + 1) if lp[p] == p]
bands = collisions = 0
for n in range(N+1):
    total = Fraction(0)
    rough = {a for a in range(1, n) if lp[n-a] > a}
    recovered = set()
    for i in range(max(0, n.bit_length()-1)):
        L = 2**(i+1)
        candidates = set(range(L+1, min(n, 2*L+1)))
        slots = []
        for p in primes:
            if p > 2*L:
                break
            if p <= L:
                candidates.difference_update(range(n % p, min(2*L+1,n), p))
            elif (s := p+n%(2*p)) <= 2*L:
                slots.append(s)
        free = candidates.difference(slots)
        assert free.isdisjoint(recovered)
        recovered.update(free)
        total += Fraction(len(free), L)
        collisions += len(slots) - len(set(slots))
        bands += 1
    assert recovered == rough.difference({1,2})
    mass = sum(Fraction(1, a) for a in rough)
    assert total <= 2*mass and mass <= total+2
print(N+1, bands, collisions)
