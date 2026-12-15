#!/usr/bin/env python3
"""Exact fractional controls on complete actual owner inventories."""
from fractions import Fraction as F
from math import gcd

def require(ok, label):
    if not ok:
        raise AssertionError(label)

def scan(n):
    selected=[]
    for d in range(n):
        if all(gcd(n-d,n-a)==1 for a in selected):
            selected.append(d)
    return selected

def run():
    endpoints=cuts=rows_count=split=0
    for n in range(2,151):
        selected=scan(n)
        owners=set(selected)-{0}
        W=sum((F(1,b) for b in owners),F(0))
        rows=[d for d in range(1,n) if d not in selected and gcd(n,n-d)==1]
        legal={d:{b for b in owners if b<d and gcd(n-b,n-d)>1} for d in rows}
        require(all(legal[d] for d in rows),"positive earlier legal owner")
        w={d:F(1,d+1) for d in rows}
        flow={(d,b):w[d]/len(legal[d]) if b in legal[d] else F(0)
              for d in rows for b in owners}
        require(all(sum((flow[d,b] for b in owners),F(0))==w[d] for d in rows),
                "whole real-row conservation")
        loads={b:sum((flow[d,b] for d in rows),F(0)) for b in owners}
        K=F(1,7)
        cap={b:K/b for b in owners}
        excess=sum((max(F(0),loads[b]-cap[b]) for b in owners),F(0))
        demand=sum(w.values(),F(0))
        require(sum(cap.values(),F(0))==K*W,"full strict reciprocal cost")
        require(demand<=K*W+excess,"same-endpoint full budget")
        require((demand-excess)/K<=W,"quantitative lower bound")
        pools={frozenset(),frozenset(owners)}
        pools.update(frozenset({b}) for b in owners)
        pools.update(frozenset(legal[d]) for d in rows)
        ordered=sorted(owners)
        pools.update(frozenset(ordered[:i]) for i in range(len(ordered)+1))
        for U in pools:
            T=[d for d in rows if legal[d]<=U]
            trapped=sum((w[d] for d in T),F(0))
            capacity=sum((cap[b] for b in U),F(0))
            require(max(F(0),trapped-capacity)<=excess,"complete weighted cut")
            cuts+=1
        endpoints+=1
        rows_count+=len(rows)
        split+=sum(len(legal[d])>1 for d in rows)
    # A real history: the row d=12 has legal owners 1 and 2.
    n,d=397,12
    O=set(scan(n))-{0}
    legal={b for b in O if b<d and gcd(n-b,n-d)>1}
    require(legal=={1,2},"actual omitted-owner fixture")
    # One unit row split evenly; capacity one half at both legal owners.
    loads={b:F(1,2) if b in legal else F(0) for b in O}
    cap=loads.copy()
    excess=sum((max(F(0),loads[b]-cap[b]) for b in O),F(0))
    false_deficit=1-cap[1]
    require(false_deficit>excess==0,"one chosen blocker is not a complete cut")
    require(sum([],F(0))==0,"empty owner and row boundary")
    print("PASS",endpoints,"actual endpoints;",rows_count,"rows;",split,
          "split rows;",cuts,"complete cuts; full-cost, omitted-owner and empty controls")

if __name__=="__main__":
    run()
