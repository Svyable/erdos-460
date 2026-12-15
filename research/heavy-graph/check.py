#!/usr/bin/env python3
from fractions import Fraction
from math import gcd, isqrt, prod


def require(ok, data):
    if not ok:
        raise RuntimeError(data)


def prime(p):
    return p > 1 and all(p % i for i in range(2, isqrt(p)+1))


def crt(pairs):
    a, M = 0, 1
    for m, r in pairs:
        require(gcd(M, m) == 1, ('coprime', M, m))
        a += M * ((r-a) * pow(M, -1, m) % m)
        M *= m
        require(0 <= a < M, ('height', a, M))
    return a, M


def run(W, D, qs, k, mask, Z, R, N):
    maxd = 1+W*prod(qs)
    ps = []
    p = max(maxd, R*max(qs), W)+1
    while len(ps) < k:
        if prime(p):
            ps.append(p)
        p += 1
    E = lambda i,j: bool(mask >> (i*len(qs)+j) & 1)
    ds = [1+W*prod(q for j,q in enumerate(qs) if E(i,j)) for i in range(k)]
    B = prod(qs)*prod(ds)
    H = N+D+2+sum(ps)+sum(d*d for d in ds)
    a,M = crt([(W,0),(B,1)]+list(zip(ps,ds)))
    n = a+M*(H//M+1)
    require(H <= n < H+2*M, ('height',n,H,M))
    S = [0]
    for d in range(1,max(D,*ds)+1):
        if all(gcd(n-d,n-b)==1 for b in S):
            S.append(d)
    require([d for d in S if 0<d<=D]==[1],('prefix',D,S))
    require(sum((Fraction(1,d) for d in S if 0<d<=D),Fraction(0))==1,'prefix weight')
    require(all((n-1)%q==0 for q in qs),'owner1')
    for i,(p,d) in enumerate(zip(ps,ds)):
        require(1<d<p<n and d*d<n and n%p==d and n%d==1,('first hit',i,p,d))
        require(gcd(n-d,n)==1,('anchor eligible',n,d))
        c=n//p
        require(c>0 and all(c%r for r in range(2,D+1) if prime(r)),('cofactor rough',p,c))
        for j,q in enumerate(qs):
            actual=(c%q==0 and q>Z and R*q<p and 1<d)
            require(actual==E(i,j),('graph',i,j,actual,mask))
        if any(E(i,j) for j in range(len(qs))):
            require(d not in S and all((n-b)%p for b in S if b<=d),('actual late owner',p,d,S))
    return n,ps,ds,S,M


def main():
    count=edges=rows=0
    for mask in range(64):
        run(6,3,[5,7],3,mask,3,2,10**8)
        count+=1;rows+=3;edges+=6
    for mask in (0,1,0b101010101,0b111000111,511):
        run(6,3,[5,7,11],3,mask,3,2,10**12)
        count+=1;rows+=3;edges+=9
    for mask in (0,15,5,9):
        run(30,5,[7,11],2,mask,5,3,10**10)
        count+=1;rows+=2;edges+=4
    n,ps,ds,S,M=run(6,3,[5,7],3,63,3,2,0)
    print('CRT histories',count,'target rows',rows,'exact label-edge checks',edges)
    print('complete 2x3 fixture','n',n,'targets',ps,'hits',ds,'prefix selected',S,'modulus',M)
    print('all controls passed: full, empty, partial graphs; strict height and roughness; actual gcd prefixes')


if __name__=='__main__':
    main()
