#!/usr/bin/env python3
"""Independent checker: recompute P_b(n) via literal gcd greedy (the Er77c/ErGr80
definition, offsets a_k scanned in increasing order) with exact Fractions, and
compare with greedy_exact output. No shared code with greedy_exact.c."""
import sys
from fractions import Fraction
from math import gcd
def lpf(m):
    a=2
    while a*a<=m:
        if m%a==0: return a
        a+=1
    return m
def P(n,include_zero):
    sel=[0] if include_zero else []   # offsets a_i
    s=Fraction(0)
    for a in range(1,n):
        if all(gcd(n-a,n-ai)==1 for ai in sel):
            sel.append(a)
            if n-a>=2 and lpf(n-a)<=a: s+=Fraction(1,a)
    return s
def U(n):
    seen=set(); s=Fraction(0)
    for d in range(1,n):
        m=n-d
        if m>=2:
            p=lpf(m)
            if p<=d and p not in seen: seen.add(p); s+=Fraction(1,d)
    return s
rows={int(l.split()[0]):list(map(float,l.split()[1:])) for l in open(sys.argv[1])}
M=int(sys.argv[2]); bad=0
for n in range(1,M+1):
    a,b,u=float(P(n,False)),float(P(n,True)),float(U(n))
    r=rows[n]
    if abs(a-r[0])>1e-9 or abs(b-r[1])>1e-9 or abs(u-r[2])>1e-9: bad+=1; print("MISMATCH",n,a,b,u,r)
print(f"checked n<=%d, mismatches=%d"%(M,bad))
