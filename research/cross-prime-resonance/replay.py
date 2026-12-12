#!/usr/bin/env python3
"""Exact independently implemented first-hit / cross-prime CRT regression."""
from functools import lru_cache
from math import gcd,isqrt

if not __debug__:
    raise RuntimeError("Assertions disabled; do not use -O")

def primes_upto(n):
    s=[True]*(n+1)
    s[:2]=[False,False]
    for p in range(2,isqrt(n)+1):
        if s[p]:
            for q in range(p*p,n+1,p):
                s[q]=False
    return [p for p in range(2,n+1) if s[p]]

def factors(t,ps):
    out=[]
    for p in ps:
        if p*p>t:break
        if t%p==0:
            out.append(p)
            while t%p==0:t//=p
    if t>1:out.append(t)
    return out

@lru_cache(None)
def greedy(n):
    s=[0]
    for b in range(1,n):
        if all(gcd(n-b,n-c)==1 for c in s):
            s.append(b)
    return tuple(s)

def check_first_hit():
    checked=descents=anchor=0
    for n in range(3,351):
        gs=greedy(n)
        ss=set(gs)
        ps=primes_upto(n)
        for p in ps:
            r=n%p
            if not 0<r<n:continue
            assert all((n-c)%p!=0 for c in gs if c<r)
            if r not in ss:
                witnesses=[(c,q) for c in gs if c<r
                   for q in factors(gcd(n-c,n-r),ps)]
                assert witnesses, (n,p,r)
                assert all(q<p and q<=r for c,q in witnesses)
                assert all(sum((n-d)%q==0 for d in gs)==1
                           for c,q in witnesses)
                if gcd(r,n)==1:
                    assert all(c>0 and q<r for c,q in witnesses)
                    descents+=1
                if any(c==0 for c,q in witnesses):anchor+=1
            checked+=1
    assert 2 not in greedy(8)
    print("FIRST_HIT_PASS",checked,"strict_coprime_descents",descents,
          "zero_anchor_cases",anchor,"boundary_n8_p3_r2")
    return checked

def check_resonance():
    checks=0
    for n in range(5,361):
        ps=primes_upto(min(n-1,41))
        for p in ps:
            r=n%p
            J=(n-r-1)//p+1
            for q in ps:
                if q==p:continue
                L=min(q,J,20)
                hits=[j for j in range(L) if (n-r-j*p)%q==0]
                assert len(hits)<=1,(n,p,q,r,L,hits)
                checks+=1
    assert [j for j in range(5) if (21-1-j*2)%3==0]==[1,4]
    print("CROSS_PRIME_PASS",checks,
          "at_most_one_blocker_per_q_window","repeat_after_period")
    return checks

def check_causal_flip():
    n,r,p,L=13,3,5,2
    qs=[2]
    ss=set(greedy(n))
    assert len(qs)<L
    assert all(q>=L and gcd(q,p)==1 for q in qs)
    histories=[]
    for j in range(L):
        b=r+j*p
        assert b<n
        if b not in ss:
            assert any((n-b)%q==0 for q in qs)
        histories.append((j,b,b in ss))
    assert histories==[(0,3,False),(1,8,True)]
    assert (n-8)%p==0
    print("CAUSAL_FLIP_PASS",histories)

if __name__=="__main__":
    a=check_first_hit()
    b=check_resonance()
    check_causal_flip()
    print("TOTAL",a+b,"first-hit / q-window checks PASS")
