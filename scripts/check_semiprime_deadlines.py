#!/usr/bin/env python3
"""Finite exact-rational check of semiprime deadline and distinct-owner cost."""
from fractions import Fraction
N=2048
factors=[[] for _ in range(N+1)]
for p in range(2,N+1):
    if not factors[p]:
        for m in range(p,N+1,p): factors[m].append(p)
primes=[p for p in range(2,N+1) if factors[p]==[p]]

def main():
    cases=edges=forced=charged=shared=0
    max_ratio=Fraction(0)
    for n in range(3,N+1):
        for zero in (False,True):
            owner=dict.fromkeys(factors[n],0) if zero else {}
            selected=[]
            for d in range(1,n):
                if all(p not in owner for p in factors[n-d]):
                    selected.append(d)
                    owner.update(dict.fromkeys(factors[n-d],d))
            deadlines={}
            counts={}
            for q in primes:
                if q>=n: break
                if q*q<=n: continue
                for p in primes:
                    if p*q>=n: break
                    d=n-p*q
                    edges+=1
                    assert min(owner[p],owner[q])<=d
                    if d<q:
                        forced+=1
                        assert owner[p]<=d
                    if owner[p]>d and owner[q]>0:
                        assert owner[q]<d
                        deadlines[q]=min(deadlines.get(q,d),d)
                        counts[q]=counts.get(q,0)+1
                        charged+=1
            assert len({owner[q] for q in deadlines})==len(deadlines)
            assert all(owner[q]<d for q,d in deadlines.items())
            cost=sum((Fraction(1,d) for d in deadlines.values()),Fraction(0))
            W=sum((Fraction(1,d) for d in selected),Fraction(0))
            assert cost<=W
            max_ratio=max(max_ratio,cost/W)
            shared+=sum(v-1 for v in counts.values())
            cases+=1
    print(f'PASS: {cases} greedy inputs; {edges} semiprime edges; {forced} forced deadlines; {charged} charged edges; {shared} repeated large-prime charges deduplicated')
    print('Maximum certified lower-bound / full weight:',float(max_ratio))
if __name__=='__main__': main()
