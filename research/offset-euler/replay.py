#!/usr/bin/env python3
"""Independent exact rational checks of the anchored offset Euler envelope."""
from fractions import Fraction
from math import gcd, isqrt, prod
from collections import Counter


def require(ok, detail):
    if not ok:
        raise AssertionError(detail)


def prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p)+1))


def scan(n, X, anchor=True):
    A = [0] if anchor and n > 0 else []
    for a in range(1, min(X+1,n)):
        if all(gcd(n-a,n-b)==1 for b in A):
            A.append(a)
    return A


def weight(A):
    return sum((Fraction(1,a) for a in A if a), Fraction())


def product(primes):
    return prod((Fraction(p,p-1) for p in primes), start=Fraction(1))


def allowed(n,X):
    return [p for p in range(2,X+1) if prime(p) and n%p]


def large(M,X):
    return [p for p in range(M+1,X+1) if prime(p)]


def main():
    count = Counter()
    for n in range(2,301):
        A = scan(n,n-1)
        for a in A[1:]:
            require(gcd(a,n)==1, ('anchor',n,a))
            count['selected offset coprimality'] += 1
        for X in sorted({0,1,2,n//3,n//2,n-1,n,n+1}):
            prefix = [a for a in A if a<=X]
            tail = [a for a in A if a>X]
            h = weight(prefix)
            require(h <= product(allowed(n,X)), ('euler',n,X,A))
            require(h+weight(tail)==weight(A), ('split',n,X))
            count['full-history cutoff comparisons'] += 1
    for M in range(3,13):
        Q = prod(i for i in range(1,M+1) if i%3)
        n = 2*((3*M+1)*Q)**2
        for K in (1,2,3):
            X=M**K
            A=scan(n,X)
            require(n%3==2 and all(n%p==0 for p in range(2,M+1) if prime(p) and p!=3), ('mask',M))
            h=weight(A)
            P=product(allowed(n,X))
            E=product(large(M,X))
            require(h<=P<=Fraction(3,2)*E, ('mask envelope',M,K,A))
            # Check the exact finite factorial valuation lower bound by direct counting.
            for p in large(M,X):
                exponent=0
                pp=p
                while pp<=X:
                    exponent+=X//pp
                    pp*=p
                require(exponent>=X//p and X<=2*p*(X//p), ('factorial rounding',M,K,p))
                count['factorial valuation checks'] += 1
            count['actual locked polynomial prefixes'] += 1
    # Dropping the anchor invalidates the bound: minimum n, then cutoff.
    first=None
    for n in range(2,10):
        for X in range(n):
            if weight(scan(n,X,False))>product(allowed(n,X)):
                first=(n,X,scan(n,X,False));break
        if first:break
    require(first==(4,2,[1,2]), ('unanchored falsifier',first))
    require(weight(scan(8,7))==Fraction(176,105)>Fraction(3,2)*product(large(3,3)), 'cutoff is not a full-sum bound')
    require(product(large(3,3))==1 and weight(scan(8,3))==Fraction(4,3), 'empty window boundary')
    print(dict(count))
    print('unanchored minimum:',first)
    print('masked cutoff versus full-sum falsifier: n=8, X=3')
    print('OFFSET_EULER_REPLAY_PASS')

if __name__=='__main__':
    main()
