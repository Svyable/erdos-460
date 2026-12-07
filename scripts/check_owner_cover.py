#!/usr/bin/env python3
"""Integer-scaled dual certificates for causal owner covers; no solver required."""
from math import gcd
from collections import defaultdict
from fractions import Fraction

SCALE = 1 << 40
LIMIT = 512
SAMPLES = (768, 954, 1024, 2048, 4096)

def factor_table(N):
    factors = [[] for _ in range(N + 1)]
    for p in range(2, N + 1):
        if not factors[p]:
            for m in range(p, N + 1, p):
                factors[m].append(p)
    return factors

def greedy(n, zero, factors):
    owner = dict.fromkeys(factors[n], 0) if zero else {}
    selected = []
    for d in range(1, n):
        if all(p not in owner for p in factors[n-d]):
            selected.append(d)
            owner.update(dict.fromkeys(factors[n-d], d))
    return selected, owner

def arithmetic_deadlines(n, factors):
    deadlines = {}
    for d in range(1,n):
        ps = factors[n-d]
        small = [p for p in ps if p<=d]
        forced = ps if not small else small if len(small)==1 else []
        for p in forced:
            deadlines.setdefault(p,d)  # scan in increasing offset order
    return deadlines

def demands(n, zero, factors, delays, deadlines=None):
    # Assumption a(p)>=D forbids positive owners e<D divisible by p.
    deadlines = deadlines or {}
    allowed = [False] + [all(delays.get(p, 0)<=e<=deadlines.get(p,n) for p in factors[n-e])
                          and not (zero and gcd(n-e, n)>1) for e in range(1,n)]
    by_prime = defaultdict(list)
    for e in range(1,n):
        if allowed[e]:
            for q in factors[n-e]: by_prime[q].append(e)
    C = {}
    for d in range(1,n):
        if zero and gcd(n-d,n)>1:
            continue  # this hit can be covered for free by initial zero
        candidates = {d} if allowed[d] else set()
        for q in factors[n-d]:
            for e in by_prime[q]:
                if e>=d: break
                candidates.add(e)
        C[d] = sorted(candidates)
    return allowed,C

def singleton_filter(n, factors, allowed, C):
    # One pass only; iterating to closure would essentially replay the greedy rule.
    forced = {c[0] for c in C.values() if len(c)==1}
    reserved = {p for a in forced for p in factors[n-a]}
    A = [ok and (a in forced or not any(p in reserved for p in factors[n-a]))
         for a,ok in enumerate(allowed)]
    return A,{d:[a for a in c if A[a]] for d,c in C.items()},forced

def dual(n,C):
    remaining = [0] + [SCALE//a for a in range(1,n)]
    y = {}
    for d, choices in C.items():
        assert choices
        t = min(remaining[a] for a in choices)
        if t:
            y[d] = t
            for a in choices: remaining[a] -= t
    # Verify dual inequalities independently of incremental bookkeeping.
    loads = defaultdict(int)
    for d,t in y.items():
        assert t>=0
        for a in C[d]: loads[a] += t
    assert all(v <= SCALE//a for a,v in loads.items())
    return sum(y.values()), y

def main():
    factors = factor_table(max(SAMPLES))
    cases = conditional = strict = improved = demands_count = delayed_demands = 0
    min_ratio = Fraction(1)
    max_gain = Fraction(0)
    deadline_improved = deadline_removed = deadline_count = 0
    min_aligned_ratio = Fraction(1)
    exact_aligned = singleton_exact = singleton_improved = 0
    min_singleton_ratio = Fraction(1)
    max_aligned_gain = Fraction(0)
    for n in (*range(3,LIMIT+1), *SAMPLES):
        for zero in (False,True):
            selected, owner = greedy(n,zero,factors)
            S = set(selected)
            W = sum((Fraction(1,a) for a in selected),Fraction(0))
            # Exact independent baseline: forced-rough hits are singleton covers.
            rough = sum(SCALE//d for d in range(1,n) if all(q>d for q in factors[n-d]))
            A,C = demands(n,zero,factors,{})
            assert all(A[a] for a in S)
            assert all(S.intersection(c) for c in C.values())
            u,_ = dual(n,C)
            assert rough<=u and Fraction(u,SCALE)<=W
            min_ratio = min(min_ratio, Fraction(u,SCALE)/W)
            if u>rough: strict+=1
            demands_count+=len(C)
            # Unconditional upper deadlines are computed without the owner map.
            deadlines = arithmetic_deadlines(n,factors)
            assert all(owner[p]<=d for p,d in deadlines.items())
            E,F = demands(n,zero,factors,{},deadlines)
            assert all(E[a] for a in S)
            assert all(S.intersection(c) for c in F.values())
            assert all(set(F[d])<=set(C[d]) for d in F)
            t,_ = dual(n,F)
            aligned=max(u,t)
            assert Fraction(aligned,SCALE)<=W
            exact_aligned += aligned == sum(SCALE//a for a in selected)
            min_aligned_ratio=min(min_aligned_ratio,Fraction(aligned,SCALE)/W)
            max_aligned_gain=max(max_aligned_gain,Fraction(aligned-u,SCALE))
            deadline_improved+=aligned>u
            deadline_removed+=sum(A)-sum(E)
            deadline_count+=len(deadlines)
            K,G,forced = singleton_filter(n,factors,E,F)
            assert forced<=S and all(K[a] for a in S)
            assert all(S.intersection(c) for c in G.values())
            g,_ = dual(n,G)
            strongest=max(aligned,g)
            assert Fraction(strongest,SCALE)<=W
            singleton_exact+=strongest==sum(SCALE//a for a in selected)
            singleton_improved+=strongest>aligned
            min_singleton_ratio=min(min_singleton_ratio,Fraction(strongest,SCALE)/W)
            # Conditional diagnostic only: delays sampled from actual owner map.
            # They are NOT assumptions used by the unconditional certificate.
            delays = {p:2*p+1 for p,a in owner.items() if a>2*p}
            B,D = demands(n,zero,factors,delays,deadlines)
            assert all(B[a] for a in S)
            assert all(S.intersection(c) for c in D.values())
            assert all(set(D[d])<=set(C[d]) for d in D)
            for d,c in D.items():
                if any(d<delays.get(p,0) for p in factors[n-d]):
                    delayed_demands+=1
                    assert d not in c
                    assert all(a<d and any(q not in delays or a>=delays[q]
                        for q in factors[n-d] if (n-a)%q==0) for a in c)
            v,_ = dual(n,D)
            # Any universal dual remains feasible after removing owner columns.
            # The greedy heuristic itself need not be monotone, so retain max.
            best=max(aligned,v)
            assert Fraction(best,SCALE)<=W
            if delays: conditional+=1
            if best>aligned: improved+=1
            max_gain=max(max_gain,Fraction(best-aligned,SCALE))
            cases+=1
    print(f'PASS: {cases} inputs; {demands_count} universal demands; {conditional} inputs with delayed-prime assumptions; {delayed_demands} restricted demands')
    print(f'Universal certificate exceeds rounded rough baseline on {strict} inputs; conditional heuristic improves on {improved} inputs')
    print(f'Minimum universal certificate / true weight: {float(min_ratio):.9f}')
    print(f'Unconditional arithmetic deadlines: {deadline_count}; owner columns removed: {deadline_removed}; improved certificates: {deadline_improved}; exact rounded matches: {exact_aligned}')
    print(f'Minimum aligned certificate / true weight: {float(min_aligned_ratio):.9f}; max deadline absolute gain: {float(max_aligned_gain):.9f}; max conditional absolute gain: {float(max_gain):.9f}')
    print(f'One-pass singleton conflict filter: {singleton_improved} improvements over arithmetic-deadline dual; {singleton_exact} exact rounded matches; minimum ratio {float(min_singleton_ratio):.9f}')
    # Known obstruction to simply charging every greedy selected demand at full cost.
    n=954
    selected,owner=greedy(n,False,factors)
    allowed,C=demands(n,False,factors,{},arithmetic_deadlines(n,factors))
    assert allowed[19] and 19 not in selected
    assert {owner[p] for p in factors[n-19] if owner[p]>19}=={29,41}
    assert Fraction(1,29)+Fraction(1,41)>Fraction(1,19)
    t,_=dual(n,C)
    rounded=sum(SCALE//a for a in selected)
    assert t<rounded
    print(f'Known non-exact case: n=954, no zero, rounded greedy minus dual = {rounded-t}/{SCALE}')
    K,G,forced=singleton_filter(n,factors,allowed,C)
    assert 2 in forced and not K[19]
    assert dual(n,G)[0]==rounded
    print('One-pass singleton conflict filter repairs n=954 without using the greedy owner map.')

if __name__=='__main__': main()
