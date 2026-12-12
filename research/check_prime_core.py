#!/usr/bin/env python3
"""Exact anchored-history replay of complete-neighborhood prime peeling."""
from collections import Counter
from math import gcd, isqrt, lcm

def require(ok, detail):
    if not ok:
        raise RuntimeError(detail)

def factor(value):
    out=[]
    d=2
    while d*d<=value:
        if value%d==0:
            out.append(d)
            while value%d==0:
                value//=d
        d+=1
    if value>1:
        out.append(value)
    return out

def scan(n):
    selected=[0]
    for a in range(1,n):
        if all(gcd(n-a,n-b)==1 for b in selected):
            selected.append(a)
    owners={}
    for b in selected:
        for q in factor(n-b):
            require(q not in owners,("duplicate prime owner",n,b,q))
            owners[q]=b
    return selected,owners

def legal_labels(n,Z,R,owners,row):
    p,j=row
    return {q for q in factor(n//p-j)
            if q!=p and q>Z and R*q<p and 0<owners[q]<n%p+j*p}

def graph(n,J,Z,R,owners):
    edges={}
    for p in range(2,n+1):
        if factor(p)!=[p]:
            continue
        for j in range(min(J,n//p)):
            row=(p,j)
            if n%p+j*p<n:
                adj=legal_labels(n,Z,R,owners,row)
                if adj:
                    edges[row]=adj
    return edges

def peel(edges,K,reverse=False):
    remaining=set(edges)
    available=set().union(*edges.values()) if edges else set()
    charged={}
    while available:
        low=[q for q in available if sum(q in edges[r] for r in remaining)<=K]
        if not low:
            break
        q=(max if reverse else min)(low)
        hits={r for r in remaining if q in edges[r]}
        require(q not in charged,"label charged twice")
        charged[q]=hits
        remaining-=hits
        available.remove(q)
    return remaining,charged

def verify(n,edges,owners,J,Z,R,K,stats):
    remaining,charged=peel(edges,K)
    other,_=peel(edges,K,True)
    require(remaining==other,("order changes core",n,K))
    deleted=set()
    for q,rows in charged.items():
        require(len(rows)<=K,("fibre cap",n,q,K))
        require(not deleted.intersection(rows),("row charged twice",n))
        require(all(q in edges[r] for r in rows),("illegal charge",n,q))
        deleted.update(rows)
        require(all(q not in edges[r] for r in remaining),("deleted option survived",n,q))
    require(deleted.isdisjoint(remaining) and deleted|remaining==set(edges),"partition")
    for r in remaining:
        for q in edges[r]:
            fibre=[s for s in remaining if q in edges[s]]
            require(len(fibre)>K,("incomplete core",n,q,K))
            require(len({p for p,j in fibre})==len(fibre),("repeated target",n,q))
    D=lcm(*(p for p,j in edges)) if edges else 1
    weights={r:D*(r[0].bit_length()-1)//r[0] for r in edges}
    lost=sum(weights[r] for r in deleted)
    bound=8*D*K*(n.bit_length()-1)
    require(R*lost<=bound,("global deletion budget",n,J,Z,R,K))
    owner_pool=sorted({owners[q] for adj in edges.values() for q in adj})
    if len(owner_pool)<=7:
        cuts=[{b for i,b in enumerate(owner_pool) if mask&(1<<i)}
              for mask in range(1<<len(owner_pool))]
    else:
        cuts=[set(owner_pool[:i]) for i in range(len(owner_pool)+1)]
        cuts += [{b} for b in owner_pool]
    for cut in cuts:
        forced=lambda r: all(owners[q] in cut for q in edges[r])
        before=sum(weights[r] for r in edges if forced(r))
        after=sum(weights[r] for r in remaining if forced(r))
        require(0<=before-after<=lost,("cut partition",n,K,cut))
        require(R*before<=bound+R*after,("uniform cut transfer",n,K,cut))
        stats["cuts"]+=1
    stats["cores"]+=1
    stats["charged_rows"]+=len(deleted)
    stats["retained_rows"]+=len(remaining)
    stats["rows"]+=len(edges)

def fixtures():
    selected,owners=scan(73)
    require(selected==[0,1,2,6,8,12,14,20,24,26,30,32,36,42,44,50,54,56,62,72],
            "n=73 full scan")
    require((owners[2],owners[3],owners[11],owners[29])==(1,1,62,44),"n=73 owners")
    rows=[(11,0),(29,0)]
    edges={r:legal_labels(73,1,1,owners,r) for r in rows}
    require(edges=={(11,0):{2,3},(29,0):{2}},"n=73 complete neighborhoods")
    remain,charges=peel(edges,1)
    require(remain==set() and charges[3]=={(11,0)} and charges[2]=={(29,0)},
            "n=73 two-step cascade")
    assignment={r:2 for r in rows}
    counts=Counter(assignment.values())
    require(all(counts[assignment[r]]>1 for r in rows),"static assignment control")
    _,owners47=scan(47)
    edges47={r:legal_labels(47,1,1,owners47,r) for r in [(7,0),(11,0)]}
    require(edges47=={(7,0):{2,3},(11,0):{2}} and owners47[2]==1 and owners47[3]==2,
            "n=47 actual neighborhood control")
    cut={1}
    original_forced=all(owners47[q] in cut for q in edges47[(7,0)])
    damaged_forced=all(owners47[q] in cut for q in edges47[(7,0)]-{3})
    require(not original_forced and damaged_forced,"dropping an option changes the cut")
    _,owners61=scan(61)
    require(all(owners61[q]==1 for q in [2,3,5]),"n=61 shared owner")
    require(legal_labels(61,1,1,owners61,(11,0))=={5} and
            legal_labels(61,1,1,owners61,(17,0))=={3},"n=61 distinct low labels")
    print("FIXTURE n=73 complete graph: (11,0)->{2,3}; (29,0)->{2}; both owners=1")
    print("FIXTURE n=73 K=1: peel 3, then 2, core empty; static all-to-2 misses both")
    print("FALSIFIER n=47: removing label 3 while retaining its row changes owner cut {1}")
    print("FIXTURE n=61: two degree-one labels have the same actual owner")

def main():
    fixtures()
    stats=dict(cores=0,cuts=0,rows=0,charged_rows=0,retained_rows=0)
    endpoints=list(range(2,301))+[360,600,840]
    for n in endpoints:
        _,owners=scan(n)
        for J,Z,R in [(1,1,1),(3,3,2),(8,8,4)]:
            edges=graph(n,J,Z,R,owners)
            for K in [0,1,2,4,8]:
                verify(n,edges,owners,J,Z,R,K,stats)
    require(stats["charged_rows"]>0 and stats["retained_rows"]>0,"vacuous replay")
    print("PASS endpoints="+str(len(endpoints))+" "+str(stats))
if __name__=="__main__":
    main()
