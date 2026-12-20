from math import gcd, isqrt
from fractions import Fraction

def prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p)+1))

def scan(n):
    chosen = [n]
    rough = set()
    for a in range(1, n):
        m = n-a
        if all(gcd(m,b)==1 for b in chosen):
            chosen.append(m)
            if all(m%d for d in range(2,min(m,a)+1)):
                rough.add(m)
    return set(chosen[1:]), rough

def mass(S):
    return sum((Fraction(1,p) for p in S),Fraction())

scans = {n:scan(n) for n in range(1,521)}
tests = changes = 0
for Q in range(32,513):
    for s in range(2,7):
        for D in (16,31):
            P = [p for p in range(s+1,D-s+1) if prime(p)]
            holes = [q for q in range(2,D+1) if prime(q) and Q%q]
            core = [p for p in P if all((Q-p)%q for q in holes if q<=s+p)]
            assert mass(P) <= 2*(mass([s+p for p in core])+mass(holes)*mass(range(1,D+1)))
            B = {Q-p for p in core if Q%p==0}
            for n in range(Q-s,Q+s+1):
                A,R = scans[n]
                if n in (Q,Q+1):
                    assert not B & A
                elif Q not in A:
                    assert {Q-p for p in core} <= A
                    assert B <= (R if n<Q else A-R)
                    changes += len(B)
                tests += 1
print("window checks and witnessed memberships", tests, changes)
