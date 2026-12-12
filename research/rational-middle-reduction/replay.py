#!/usr/bin/env python3
"""Finite independent rational and scaled-cost consistency checks.
The Lean theorem proves all cases; this tests the target semantics."""
from fractions import Fraction
from math import gcd, isqrt

if not __debug__:
    raise RuntimeError("Assertions disabled; run without python -O")

def greedy(n):
    used = [0]
    for b in range(1,n):
        if all(gcd(n-b,n-c)==1 for c in used):
            used.append(b)
    return used

def weight(xs):
    return sum((Fraction(1,a) for a in xs if a), Fraction(0))

def scaled(K,xs):
    return sum(K//a for a in xs if a)

anchors = list(range(2,181)) + [210,420,512,630,1024,2310]
checks=0
for n in anchors:
    accepted=greedy(n)
    for Y in sorted({1,3,max(1,isqrt(n)//2)}):
        middle=[a for a in accepted if Y<a and a*a<n]
        assert weight(middle)<=weight(accepted)
        for K in (0,1,12,127,1<<20):
            assert Fraction(scaled(K, middle),1)<=K*weight(middle)
            assert Fraction(scaled(K, accepted),1)<=K*weight(accepted)
            checks+=2
print(f"PASS {len(anchors)} anchors, {checks} exact rational/floor inequalities")
