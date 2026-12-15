"""Actual same-endpoint Legal graph; independent gcd and factor scans."""
from functools import lru_cache
from math import gcd
from itertools import combinations
import random

def check(x, *ctx):
    if not x: raise AssertionError(ctx)

@lru_cache(None)
def factors(m):
    fs=[]; p=2
    while p*p<=m:
        if m%p==0:
            fs.append(p)
            while m%p==0: m//=p
        p+=1
    if m>1: fs.append(m)
    return tuple(fs)

def graph(n,J,Z,R):
    direct=[0]
    for d in range(1,n):
        if all(gcd(n-d,n-b)==1 for b in direct): direct.append(d)
    own={}; chosen=[]
    for d in range(n):
        fs=factors(n-d)
        if all(q not in own for q in fs):
            chosen.append(d)
            own.update((q,d) for q in fs)
    check(direct==chosen,"history",n)
    edges={}
    for p in range(2,n+1):
        if factors(p)!=(p,): continue
        for j in range(min(J,n//p)):
            d=n%p+j*p; c=n//p-j
            if not (0<d<own[p] and d<n and gcd(c,n)==1 and
                    all(q>Z for q in factors(c))): continue
            qs={q for q in factors(c) if q!=p and q>Z and 0<own[q]<d and R*q<p}
            if qs:
                check(all(gcd(n-d,n-own[q])>1 for q in qs),"legal",n,p,j)
                edges[(p,j)]=qs
    return edges,own

def solve(edges,own,w,c,K,order,mode="both"):
    active=set(edges); trace=[]; qs_used=set()
    labels=sorted(set().union(*edges.values())) if edges else []
    owners=sorted({own[q] for q in labels})
    while True:
        P=[(q,{r for r in active if q in edges[r]}) for q in labels]
        B=[(b,{r for r in active if b in {own[q] for q in edges[r]}}) for b in owners]
        candidates=[("p",q,rs) for q,rs in P if 0<len(rs)<=K and mode!="owner"]
        candidates += [("o",b,rs) for b,rs in B if rs and sum(w[r] for r in rs)<=c[b] and mode!="prime"]
        if not candidates: break
        if order=="owner": candidates.sort(key=lambda t:(t[0]!="o",t[1]))
        elif order=="reverse": candidates.sort(key=lambda t:(t[0]!="p",-t[1]))
        kind,v,rs=candidates[0]
        if kind=="p":
            check(v not in qs_used,"duplicate prime charge",v)
            qs_used.add(v)
        else:
            check(sum(w[r] for r in rs)<=c[v],"owner budget",v)
        trace.append((kind,v,rs))
        active-=rs
    return active,trace

def deficit(rows,edges,own,w,c):
    bs={own[q] for r in rows for q in edges[r]}
    return max(0,sum(w[r] for r in rows)-sum(c[b] for b in bs))

def cuts(rows):
    rr=sorted(rows)
    if len(rr)<=9:
        for mask in range(1<<len(rr)):
            yield {r for i,r in enumerate(rr) if mask>>i&1}
    else:
        yield set(rr);yield set()
        rng=random.Random(460)
        for _ in range(64):
            yield {r for r in rr if rng.getrandbits(1)}

def best_cut(rows,edges,own,w,c):
    bs=sorted({own[q] for r in rows for q in edges[r]})
    if len(bs)>12: return None
    return max(deficit({r for r in rows if {own[q] for q in edges[r]}<=set(U)},edges,own,w,c)
               for t in range(len(bs)+1) for U in combinations(bs,t))

def run():
    checks=graphs=empty=nonempty=coowned=preserved=0
    cascade=None;joint_ex=None;false_split=None
    D=128
    for n in range(3,401):
        for J,Z,R in ((2,2,1),(3,2,1),(4,3,2)):
            edges,own=graph(n,J,Z,R)
            if not edges: continue
            rows=set(edges);graphs+=1
            labels=set().union(*edges.values())
            bs={own[q] for q in labels}
            coowned+=len(bs)<len(labels)
            w={r:D*(r[0].bit_length()-1)//r[0] for r in rows}
            for K,L in ((1,8),(1,32),(2,64)):
                c={b:L//b for b in bs}
                rest,tr=solve(edges,own,w,c,K,"prime")
                rest2,tr2=solve(edges,own,w,c,K,"owner")
                rest3,tr3=solve(edges,own,w,c,K,"reverse")
                check(rest==rest2==rest3,"confluence",n,J,Z,R,K,L)
                nonempty+=bool(rest);empty+=not rest
                for r in rest:
                    for q in edges[r]:
                        check(sum(q in edges[s] for s in rest)>K,"prime core",n)
                        b=own[q]
                        check(sum(w[s] for s in rest if b in {own[t] for t in edges[s]})>c[b],"owner core",n)
                prime_loss=sum(sum(w[r] for r in rs) for kind,v,rs in tr if kind=="p")
                check(R*prime_loss<=8*D*K*(n.bit_length()-1),"global budget",n)
                check(R*sum(w.values())<=R*sum(w[r] for r in rest)+8*D*K*(n.bit_length()-1)+R*sum(c.values()),"mass bound",n)
                for A in cuts(rows):
                    checks+=1
                    check(deficit(A,edges,own,w,c)<=deficit(A&rest,edges,own,w,c)+prime_loss,"all cuts",n)
                    cur=set(A)
                    for kind,v,removed in tr:
                        nxt=cur-removed
                        if kind=="o":
                            check(deficit(cur,edges,own,w,c)<=deficit(nxt,edges,own,w,c),"exact owner",n)
                        cur=nxt
                r1,_=solve(edges,own,w,c,K,"prime","prime")
                e1={r:edges[r] for r in r1}
                r2,_=solve(e1,own,w,c,K,"owner","owner")
                if cascade is None and r2!=rest:
                    cascade=(n,J,Z,R,K,L,sorted(rows),sorted(r2),sorted(rest),
                             [(kind,v,sorted(rs)) for kind,v,rs in tr])
                own_only,_=solve(edges,own,w,c,K,"owner","owner")
                a=best_cut(rows,edges,own,w,c)
                b=best_cut(own_only,edges,own,w,c)
                if a is not None and b is not None:
                    check(a==b,"owner optimum",n);preserved+=1
                if joint_ex is None and rest and tr:
                    joint_ex=(n,J,Z,R,K,L,sorted(rest),[(kind,v,sorted(rs)) for kind,v,rs in tr])
    print("graphs",graphs,"confluent cases",empty+nonempty,"nonempty",nonempty,
          "all-cut checks",checks,"owner-only exact optima",preserved,"coowned graphs",coowned)
    # A genuine mixed cascade; capacities are deliberately nonharmonic
    # to isolate the structural necessity of alternating the two rules.
    E,o=graph(116,8,2,1)
    w={r:128*(r[0].bit_length()-1)//r[0] for r in E}
    c={1:0,5:176,25:0}
    rest,tr=solve(E,o,w,c,3,"prime")
    a,_=solve(E,o,w,c,3,"prime","prime")
    b,_=solve({r:E[r] for r in a},o,w,c,3,"owner","owner")
    check(not rest and sorted(b)==[(11,5),(17,1),(19,1)],"actual mixed cascade")
    check([(kind,v) for kind,v,_ in tr]==[("p",7),("o",5),("p",5)],"cascade trace")
    check(solve(E,o,w,c,3,"owner")[0]==rest,"cascade reverse")
    for A in cuts(set(E)):
        check(deficit(A,E,o,w,c)<=sum(sum(w[r] for r in rs) for k,v,rs in tr if k=="p"),"cascade cut")
    cascade=(116,8,2,1,3,c,sorted(b),[(kind,v,sorted(rs)) for kind,v,rs in tr])
    print("one-pass cascade",cascade)
    print("nonempty core",joint_ex)
    check(cascade is not None and joint_ex is not None,"nonvacuous controls")
if __name__=="__main__": run()
