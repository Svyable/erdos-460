#!/usr/bin/env python3
"""Finite exact-rational regression, not an asymptotic proof or Lean audit."""
from fractions import Fraction as F
from math import gcd, lcm, prod, isqrt
from collections import defaultdict

def primes(z):
    return [p for p in range(2,z+1) if all(p % q for q in range(2, isqrt(p)+1))]

def weights(z):
    ps = primes(z)
    P = prod(ps)
    g = {d:F(1,prod(p-1 for p in ps if d % p == 0)) for d in range(1,z+1)
         if P % d == 0}
    G = sum(g.values(),F(0))
    w = {d: (-1)**sum(d % p == 0 for p in ps)*d*sum((v for e,v in g.items() if e%d==0),F(0))/G
         for d in g}
    assert w[1]==1 and all(abs(v)<=1 for v in w.values())
    assert G >= sum((F(1,d) for d in range(1,z+1)),F(0))
    coeff = defaultdict(F)
    for d,u in w.items():
        for e,v in w.items():
            coeff[lcm(d,e)] += u*v
    assert sum((abs(v) for v in coeff.values()),F(0)) <= z*z
    assert sum((v/d for d,v in coeff.items()),F(0)) == 1/G
    return P,G,coeff

def main():
    cases = 0
    for z in range(1,13):
        P,G,coeff = weights(z)
        for b in range(25):
            for H in range(26):
                actual = sum(gcd(m,P)==1 for m in range(b+1,b+H+1))
                rem = {d:F((b+H)//d-b//d)-F(H,d) for d in coeff}
                assert all(abs(r)<1 for r in rem.values())
                err = sum((abs(v)*abs(rem[d]) for d,v in coeff.items()),F(0))
                assert actual <= F(H)/G+err <= F(H)/G+z*z
                cases += 1
    print(f"PASS: {cases} exact-rational interval cases (z=1..12, b=0..24, H=0..25)")

if __name__=='__main__':
    main()
