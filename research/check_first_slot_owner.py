#!/usr/bin/env python3
"""Exact first-slot controls using independent complete gcd scans.
Finite regression only; no inference about asymptotic analytic supply.
"""
from math import gcd, prod
import json

def need(ok, context):
    if not ok:
        raise AssertionError(context)

def factors(m):
    out=[]
    d=2
    while d*d<=m:
        if m%d==0:
            out.append(d)
            while m%d==0:
                m//=d
        d+=1
    if m>1:
        out.append(m)
    return out

def actual(n):
    chosen=[]
    owner={}
    for b in range(n):
        if all(gcd(n-b,n-a)==1 for a in chosen):
            chosen.append(b)
            for q in factors(n-b):
                need(q not in owner, ("duplicate owner",n,b,q))
                owner[q]=b
    return chosen,owner

counts=dict(endpoints=0,owner_edges=0,nonempty_fibers=0,multiple_fibers=0,
            quotient_divisors=0,late_seed_free_rows=0,positive_blockers=0,
            tight_products=0)
first=None
primes=[p for p in range(2,601) if factors(p)==[p]]
for n in range(2,601):
    selected,owner=actual(n)
    counts["endpoints"]+=1
    for p in primes:
        if p>n:
            break
        t,r=divmod(n,p)
        if r==0:
            continue
        for b in selected:
            if not (0<b<r and b<owner[p]):
                continue
            M,gap=n-b,r-b
            need(gcd(M,t)==gcd(M,gap),("gcd",n,b,p,M,t,gap))
            labels=[q for q in factors(M) if t%q==0]
            need(all(owner[q]==b for q in labels),("invented owner",n,b,p,labels))
            Q=prod(labels)
            need(gap%Q==0 and Q<=gap<p-b,("product",n,b,p,labels,Q,gap))
            need(bool(labels)==(gcd(M,gap)>1),("edge iff",n,b,p,labels))
            counts["owner_edges"]+=1
            counts["nonempty_fibers"]+=bool(labels)
            counts["multiple_fibers"]+=len(labels)>1
            counts["tight_products"]+=bool(labels) and Q==gap
            if labels and Q==gap and first is None:
                first=dict(n=n,b=b,p=p,labels=labels,product=Q,gap=gap)
            # Prime powers and composite divisors must be transported too.
            for d in range(1,M+1):
                if M%d==0:
                    need((t%d==0)==(gap%d==0),("divisor iff",n,b,p,d))
                    counts["quotient_divisors"]+=1
        if r<owner[p] and gcd(t,n)==1:
            counts["late_seed_free_rows"]+=1
            blockers=[q for q in factors(t) if 0<owner[q]<r]
            need(blockers,("missing actual blocker",n,p,t,r))
            for q in blockers:
                b=owner[q]
                need(q!=p and (r-b)%q==0 and q<=r-b<p-b and n%q!=0,
                     ("positive blocker",n,p,q,b))
                counts["positive_blockers"]+=1

s,o=actual(61)
need(1 in s and o[5]==1 and o[11]>6 and 61%11-1==5,
     "actual positive equality control")
need(5==61%11-1 and not 5<61%11-1,"strict inequality falsifier")
need(prod([5,5])>61%11-1,"duplicate label falsifier")
need(6//2%3==0 and 6%2==0 and not 3<=6%2,"zero remainder falsifier")
need(gcd(42,43//2)==21 and gcd(42,43%2-1)==42,"late cancellation falsifier")
need(all(v>0 for v in counts.values()),("vacuous scope",counts))
print(json.dumps(dict(status="PASS",counts=counts,first_tight_fiber=first,
      controls=["actual n61","strict cap","duplicate labels","zero remainder","late cancellation"]),
      sort_keys=True))
