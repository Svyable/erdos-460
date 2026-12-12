"""Finite exact alternating upper-envelope depth, no greedy bits in refinement."""
from math import gcd,isqrt,prod
from collections import defaultdict
from fractions import Fraction
def check(ok,msg):
    if not ok:raise AssertionError(msg)
def primes(D):
    s=bytearray(b'\1')*(D+1)
    s[:2]=b'\0\0'
    for p in range(2,isqrt(D)+1):
        if s[p]:s[p*p::p]=b'\0'*((D-p*p)//p+1)
    return [p for p in range(2,D+1) if s[p]]
def graph_test(n,D):
    eligible=[d for d in range(1,D+1) if gcd(n,d)==1]
    def step(U):
        return {d for d in eligible if all(gcd(n-d,n-a)==1 for a in U if a<d)}
    S=set()
    for d in eligible:
        if all(gcd(n-d,n-a)==1 for a in S):S.add(d)
    U=set(eligible)
    k=0
    while U!=S:
        V=U&step(step(U));k+=1
        check(S<=V<=U and all(d>=2*k for d in V-S),(n,k))
        check(V!=U,("stalled",n,k))
        U=V
    return k
worst=(0,0)
for n in range(2,3001):
    k=graph_test(n,isqrt(n-1))
    if k>worst[0]:worst=(k,n)
print(f"all-input checks=2999 max_rounds={worst[0]} at_n={worst[1]}")
def run(Y,n):
    D=isqrt(n-1)
    eligible=[a for a in range(1,D+1,2) if gcd(n,a)==1]
    E=set(eligible);hits=defaultdict(list)
    for p in primes(D//2):
        if p<=Y:continue
        r=n%p
        if not r%2:r+=p
        for a in range(r,D+1,2*p):
            if a in E:hits[a].append(p)
    def step(U):
        used=set();out=set()
        for a in eligible:
            ps=hits[a]
            if used.isdisjoint(ps):out.add(a)
            if a in U:used.update(ps)
        return out
    # First-deadline envelope from previous attack (no actual selection).
    seen=set();due=set();U=set();S=set();actual=set()
    for a in eligible:
        ps=hits[a];potential=seen.intersection(ps)
        if due.isdisjoint(ps):U.add(a)
        if not potential:due.update(ps)
        elif len(potential)==1:due.update(potential)
        seen.update(ps)
        if actual.isdisjoint(ps):S.add(a);actual.update(ps)
    check(S<=U,"initial envelope")
    # Rounded enclosing reciprocal defect weights, not floating-point.
    unit=10**12
    def err(U):
        ds=U-S
        return len(ds),sum((unit+a-1)//a for a in ds)
    rows=[err(U)]
    k=0
    while U!=S:
        V=U&step(step(U));k+=1
        check(S<=V<=U and all(a>=2*k for a in V-S),(Y,k))
        check(V!=U,("stalled",Y,k))
        U=V;rows.append(err(U))
    print(f"Y={Y} D={D} rounds={k} defect_count_and_weight_upper_1e12={rows}",flush=True)
n=1
for Y in (2,3,5,7,11,13,17,19,23,29,31,37):
    n*=Y
    if Y>=13:run(Y,n)
