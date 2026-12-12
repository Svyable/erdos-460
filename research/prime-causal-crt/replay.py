#!/usr/bin/env python3
"""Independent finite validation of atomic owners, CRT prefix replay,
first-escape bands, and aggregate reciprocal weights.

The Lean proof is the certificate; this deliberately includes
positive/falsifier/boundary/perturbation pairs. Exact arithmetic only.
"""
from fractions import Fraction
from functools import lru_cache
from math import gcd, isqrt

if not __debug__:
    raise RuntimeError("Assertions disabled: run without Python -O")


@lru_cache(None)
def primes_up_to(N):
    sieve = bytearray(b"\x01") * (N+1)
    sieve[0:2] = b"\x00\x00"
    for p in range(2, isqrt(N)+1):
        if sieve[p]:
            sieve[p*p:N+1:p] = b"\x00" * ((N-p*p)//p+1)
    return [p for p in range(2,N+1) if sieve[p]]


def factors(n):
    if n < 2:
        return []
    ps = []
    for p in primes_up_to(isqrt(n)):
        if p*p > n:
            break
        if n%p == 0:
            ps.append(p)
            while n%p == 0:
                n //= p
    if n>1:
        ps.append(n)
    return ps


@lru_cache(None)
def greedy(n):
    selected = [0]
    for a in range(1,n):
        if all(gcd(n-a,n-b)==1 for b in selected):
            selected.append(a)
    return tuple(selected)


def primorial(D):
    prod=1
    for p in primes_up_to(D):
        prod*=p
    return prod


def prefix_cost(n,D):
    s=set(greedy(n))
    return sum((Fraction(1,a) for a in range(1,D+1) if a in s),
               Fraction(0))


def full_cost(n):
    return sum((Fraction(1,a) for a in greedy(n) if a),Fraction(0))


def test_prime_causal_witness():
    checks=0
    nontrivial=0
    first=None
    for n in range(2,321):
        sel=greedy(n)
        ss=set(sel)
        assert len(ss)==len(sel)
        for b in range(1,n):
            if b in ss:
                continue
            colliders=[]
            for c in sel:
                if c>=b:
                    continue
                possible=[p for p in factors(gcd(n-b,n-c))
                          if p <= b-c]
                if possible:
                    colliders.append((c,possible))
            assert colliders,(n,b,sel)
            for c,ps in colliders:
                for p in ps:
                    assert p>=2 and (n-c)%p==0 and (n-b)%p==0
                    assert all((n-d)%p for d in sel if d!=c),(n,b,c,p)
                    assert (b-c)%p==0
                    checks+=1
                    if c>0:
                        assert n%p!=0
                        nontrivial+=1
                    if first is None and n==13 and b==3:
                        first=(n,b,c,p)
    assert first==(13,3,1,2),first
    print(f"ATOMIC COVER PASS: {checks} unique-owned prime-gap witnesses, "
          f"{nontrivial} positive-owner witnesses; smallest model n=13,b=3")
    return checks


def test_crt_replay():
    comparisons=0
    sums=0
    for n in range(4,111):
        for D in range(2,min(9,n)):
            M=primorial(D)
            for k in (1,2):
                m=n+k*M
                a=greedy(n)
                b=greedy(m)
                for offset in range(0,D+1):
                    assert (offset in a)==(offset in b), (n,m,D,offset)
                    comparisons+=1
                assert prefix_cost(n,D)==prefix_cost(m,D)
                sums+=1
    # Explicit test of the precise logical limitation.
    assert primorial(2)==2
    assert prefix_cost(4,2)==prefix_cost(6,2)
    assert (3 in greedy(4)) and (3 not in greedy(6))
    assert full_cost(4)!=full_cost(6)
    # An invalid shift not divisible by P(2) can flip a prefix decision.
    assert (2 in greedy(4)) != (2 in greedy(5))
    print(f"CRT PREFIX PASS: {comparisons} actual acceptance indicators, "
          f"{sums} exact rational prefix sums; "
          "n=4/6 deep-tail falsifier; non-CRT shift rejected")
    return comparisons


def test_first_escape_band():
    checks=bands=chosen=0
    K=1<<24
    for n in range(4,501):
        pp=primes_up_to(n)
        p=next((r for r in pp if n%r!=0),None)
        if p is None or p<3 or 2*p>n:
            continue
        assert all(n%r==0 for r in pp if r<p)
        selected=set(greedy(n))
        qs=[q for q in pp if p<=q<2*p and n%q!=0]
        assert len(qs)==len(set(qs))
        for q in qs:
            assert q in selected,(n,p,q,sorted(selected))
            checks+=1
        band_floor=sum(K//q for q in qs)
        total_floor=sum(K//b for b in selected if b)
        assert band_floor<=total_floor,(n,p,qs)
        band_frac=sum((Fraction(1,q) for q in qs),Fraction(0))
        assert band_frac<=full_cost(n)
        bands+=1
        chosen+=len(qs)
    print(f"ESCAPE BAND PASS: {bands} endpoints; {checks} forced "
          f"primes; exact-rational and integer-scaled aggregate tests")
    return checks


if __name__ == "__main__":
    p=test_prime_causal_witness()
    q=test_crt_replay()
    r=test_first_escape_band()
    print(f"ALL PASS: {p+q+r} direct witness/indicator/band checks")
