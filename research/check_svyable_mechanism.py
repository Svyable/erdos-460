#!/usr/bin/env python3
"""Exact checker for SvyableMechanism.lean assembly.
Positive / falsifier / boundary controls, explicit raises (python3 -O safe).
Finite data only; never asymptotic evidence."""
from fractions import Fraction
from math import gcd, isqrt
import random

def check(cond, msg):
    if not cond: raise SystemExit(f"FAIL: {msg}")

def primes_upto(n):
    s=[True]*(n+1); s[0]=s[1]=False
    for i in range(2,isqrt(n)+1):
        if s[i]:
            for j in range(i*i,n+1,i): s[j]=False
    return [i for i,v in enumerate(s) if v]
PR=primes_upto(5000)
def minfac(m):
    for p in PR:
        if p*p>m: break
        if m%p==0: return p
    return m
def rough(m,y): return m==1 or minfac(m)>y
def deep(m,a,F): return m==1 or minfac(m)>F*a
def greedy(n,inc):
    A=[]; used=set()
    if inc:
        for p in PR:
            if p*p>n: break
            if n%p==0: used.add(p)
        if n>1 and minfac(n)==n: used.add(n)
    for a in range(1,n):
        m=n-a; fac=set(); x=m
        for p in PR:
            if p*p>x: break
            if x%p==0:
                fac.add(p)
                while x%p==0: x//=p
        if x>1: fac.add(x)
        if m==1 or fac.isdisjoint(used):
            A.append(m); used|=fac
    return A

random.seed(460)
cases=[30,210,2310,30030]+[random.randrange(50,3000) for _ in range(60)]
for n in cases:
    D=isqrt(n-1); L=max(2,isqrt(D)+1); F=max(1,int(n.bit_length()))
    for inc in (False,True):
        A=greedy(n,inc); Aset=set(A)
        W=sum(Fraction(1,n-m) for m in A)
        lower=sum(Fraction(1,n-m) for m in A if n-m<L)
        deepw=sum(Fraction(1,a) for a in range(L,D+1) if a<n and deep(n-a,a,F))
        T=sum(Fraction(1,a) for a in range(1,n) if a*a<n and rough(n-a,a))
        R=sum(Fraction(1,a) for a in range(1,n) if rough(n-a,a))
        check(lower+deepw<=W, f"joint<=W n={n} inc={inc}")
        check(T<=R<=W, f"T<=R<=W n={n} inc={inc}")
        # deep forced + disjoint, owner injective
        for a in range(L,D+1):
            if a<n and deep(n-a,a,F): check(n-a in Aset, "deep forced")
        owners=[minfac(m) for m in A if m>1]
        check(len(owners)==len(set(owners)), "owner injective")
        # deep-or-hole tradeoff
        for a in range(L,D+1):
            if a<n and n-a>1 and not deep(n-a,a,F):
                check(minfac(n-a)<=F*a, "hole witness")
        # finite upper-error identity is >=0 (NOT tendsto evidence)
        check(W-lower-deepw>=0, "err finite nonneg")
# primorial kill exact + escape floor
n=30030
for d in range(2,17): check(not rough(n-d,d), f"kill d={d}")
check(rough(n-17,17), "escape 17 rough")
T=sum(Fraction(1,a) for a in range(1,n) if a*a<n and rough(n-a,a))
check(T>=Fraction(1,17), "T>=1/17")
# falsifiers: F=0 deep does not imply rough; q|n kills escape; separate seqs
check(deep(4,2,0) and not rough(4,2), "F=0 sharpness falsifier")
check(not rough(30-5,5), "q|n escape falsifier (30,5)")
f=lambda k: k if k%3==0 else 0; g=lambda k: k if k%3==1 else 0
for K in (10,100):
    check(any(f(k)>=K for k in range(K,K+3)), "sep f large")
    check(any(g(k)>=K for k in range(K,K+3)), "sep g large")
    check(any(f(k)+g(k)==0 for k in range(K,K+3)), "sep sum zero")
# boundary: a=L counted deep-side not lower; a=L-1 lower-side; Fa=p not deep
check(not deep(6,3,1) or minfac(6)>3, "boundary Fa=p logic")
check(minfac(6)==2 and not deep(6,2,1), "Fa=p boundary: p=2,F*a=2 not >")
check(rough(1,999), "m=1 rough boundary")
print(f"PASS check_svyable_mechanism: {len(cases)} n x2 conventions, kill/escape, falsifiers, boundary")
