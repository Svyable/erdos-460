#!/usr/bin/env python3
"""Finite diagnostic of causal incidence certificates; not a sieve proof."""
from math import isqrt
from collections import Counter

N = 768
factors = [[] for _ in range(N+1)]
for p in range(2,N+1):
    if not factors[p]:
        for m in range(p,N+1,p):
            factors[m].append(p)

def check():
    windows = hits = shared = 0
    for n in range(3,N+1):
        for zero in (False, True):
            owner = dict.fromkeys(factors[n],0) if zero else {}
            for a in range(1,n):
                if all(p not in owner for p in factors[n-a]):
                    owner.update(dict.fromkeys(factors[n-a],a))
            for P in (2,4,8,16,32,64):
                for H in (2,4,8,16,32,64):
                    U = [p for p,a in owner.items() if P<=p<2*P and a>2*H*p]
                    if not U:
                        continue
                    windows += 1
                    z = isqrt(isqrt(H))
                    pairs = Counter()
                    offsets = set()
                    for p in U:
                        r = (n-1)%p+1
                        for k in range(H,2*H):
                            d = r+k*p
                            assert d<owner[p] and d<n
                            m = (n-d)//p
                            assert n-d==p*m and m>0
                            if any(q<=z for q in factors[m]):
                                continue
                            qs = [q for q in factors[m] if q!=p and q in owner and owner[q]<d]
                            assert qs
                            q = min(qs)
                            assert q>z
                            pairs[p,q] += 1
                            offsets.add((q,d))
                            hits += 1
                    assert all(v<=(H+q-1)//q for (p,q),v in pairs.items())
                    totals = Counter()
                    for (p,q),v in pairs.items(): totals[q]+=v
                    for q,v in totals.items():
                        ds = {d for t,d in offsets if t==q}
                        shared += v-len(ds)
                        assert v<=len(U)*((H+q-1)//q)
                        assert len(ds)<=(4*P*H-1)//q+1
                        multiplicity=0
                        power=1
                        while power*P<=n:
                            power*=P
                            multiplicity+=1
                        assert v<=len(ds)*multiplicity
                        if P>z:
                            assert all(all(t>z for t in factors[(n-d)//q]) for d in ds)
    print(f'PASS: {windows} nonempty delayed-prime windows; {hits} rough prerequisite incidences; {shared} reused-blocker incidences')

if __name__=='__main__': check()
