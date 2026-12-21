"""Check the constructed endpoint by direct divisor search on every translate."""
from math import lcm, factorial
from fractions import Fraction

def check(P, L, w, z, K):
    n = L + z + factorial(z)*(K+z*(z+1)+1)
    assert n > K
    charged = []
    for i in range(w+1):
        a = L+i
        t = n-a
        p = next(d for d in range(2,z+1) if t%d == 0)
        hit = p >= P and p*p <= a and p*(p+1) <= t
        assert hit == all((z-i)%d for d in range(2,P))
        if hit:
            charged.append(a)
    return charged

total = 0
for P in range(2,9):
    M = lcm(*range(1,P))
    for w in range(15):
        L = (w+1+M)**2
        for r in range(M):
            check(P,L,w,w+2+r,10**30)
            total += w+1
for k in range(41):
    L = (6*k+7)**2
    xs = check(5,L,6*k,6*k+7,10**40)
    slots = [L+6*(j//2)+2*(j%2) for j in range(k)]
    assert xs[:k] == slots
    assert sum(Fraction(1,a) for a in xs[:k]) == sum(Fraction(1,b) for b in slots)
# The length restriction cannot just be discarded. At L=25, a second
# charge at 27 would also need divisor 5, impossible two steps apart.
assert 5**2 <= 25 < 27 < 6**2 and (27-25)%5 != 0
print(total, "phase positions;", 41, "exact rational maxima")
