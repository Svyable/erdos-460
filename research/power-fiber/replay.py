#!/usr/bin/env python3
from fractions import Fraction
from math import gcd,prod,isqrt
from itertools import combinations
def require(ok,data):
    if not ok: raise AssertionError(data)
def core(a):
    while a%3==0 and a: a//=3
    return a
def mass(A):
    return sum((Fraction(1,a) for a in A),Fraction())
def frontier(A):
    d={}
    for a in A:
        k=core(a)
        d[k]=min(d.get(k,a),a)
    return set(d.values())
def check(A):
    F=frontier(A)
    require(F<=set(A) and len(F)==len({core(a) for a in A}),('support',A))
    require(all(m==min(a for a in A if core(a)==core(m)) for m in F),('minimum',A))
    require(mass(F)<=mass(A)<=Fraction(3,2)*mass(F),('mass',A))
def scan(n,X):
    A=[0]
    for a in range(1,min(n,X+1)):
        if all(gcd(n-a,n-b)==1 for b in A):A.append(a)
    return A[1:]
def prime(p):
    return p>=2 and all(p%d for d in range(2,isqrt(p)+1))
def main():
    sets=0
    for j in range(13):
        for A in combinations(range(1,13),j):
            check(A);sets+=1
    cutoffs=0
    for n in range(2,501):
        A=scan(n,n-1)
        for X in sorted({0,1,n//4,n//2,n-1,n}):
            check([a for a in A if a>X]);cutoffs+=1
    masks=0
    for M in (3,4,6,9,12,18):
        Q=prod(i for i in range(1,M+1) if i%3)
        n=2*((3*M+1)*Q)**2
        A=scan(n,M**2)
        require(all(core(a)%q for a in A for q in range(2,M+1) if prime(q)),('rough core',M))
        for X in (0,M,M**2//2):
            check([a for a in A if a>X]);masks+=1
    for j in range(1,5):
        M=3**j
        Q=prod(i for i in range(1,M+1) if i%3)
        n=2*((3*M+1)*Q)**2
        A=scan(n,M)
        require(A==[3**k for k in range(j+1)],('exact masked prefix',j))
        require(mass(A)==Fraction(3,2)*(1-Fraction(1,3**(j+1))),('sharp factor',j))
        T=[a for a in A if a>M-1]
        require(T==[M] and mass(frontier(T))==Fraction(1,M) and mass({core(a) for a in T})==1,('strip falsifier',j))
    print('finite subsets',sets,'actual full-history cuts',cutoffs,'locked prefix cuts',masks)
    print('sharp-factor actual prefixes and unbounded stripped-core distortion: PASS (four concrete prefix witnesses)')
    print('POWER_FIBER_REPLAY_PASS')
if __name__=='__main__': main()
