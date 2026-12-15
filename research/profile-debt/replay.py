"""Exact finite target-profile certificates, no assumed target selection."""
from fractions import Fraction as Q
from itertools import combinations
from math import gcd, isqrt

def need(x,*ctx):
    if not x: raise AssertionError(ctx)

def factors(m):
    out=set(); d=2
    while d*d<=m:
        if m%d==0:
            out.add(d)
            while m%d==0: m//=d
        d+=1
    if m>1: out.add(m)
    return out

def scans(n):
    S=[0]; E=[0]; used=factors(n)
    for a in range(1,n):
        if all(gcd(n-a,n-b)==1 for b in S): S.append(a)
        fs=factors(n-a)
        if not used&fs:
            E.append(a); used|=fs
    need(S==E,n,"dual actual scan")
    return set(S[1:])

def safe(n,U,c):
    return all(c==t or gcd(n-c,n-t)==1 for t in U)

def debts(n,T,U):
    return (T-U)|{b for b in range(1,min(T,default=1))
                  if gcd(n-b,n)==1 and not safe(n,U,b)}

def supports(n,T,U,b):
    return {c for c in range(1,b) if c not in T and gcd(n-c,n)==1
            and safe(n,U,c) and gcd(n-b,n-c)>1}

def credit(n,T,U):
    """Feasible greedy fractional certificate; no optimality claim."""
    rows={b:supports(n,T,U,b) for b in debts(n,T,U)}
    cap={c:Q(1,c) for c in range(1,n) if c not in T}
    w={}
    # An empty support makes this proposed profile impossible.
    for b in rows:
        if not rows[b]:
            return Q(n),{b:Q(n)},rows
    for b in sorted(rows,key=lambda b:(max(rows[b]),b)):
        w[b]=min(cap[c] for c in rows[b])
        for c in rows[b]: cap[c]-=w[b]
    for c in cap:
        need(sum((w[b] for b in w if c in rows[b]),Q(0))<=Q(1,c),
             n,T,U,c,"capacity")
    return sum((Q(1,t) for t in U),Q(0))+sum(w.values(),Q(0)),w,rows

def check(n,T,S):
    D=max(T); actual=T&S
    values=[]
    rows_checked=0
    for k in range(len(T)+1):
        for u in combinations(sorted(T),k):
            U=set(u)
            value,w,rows=credit(n,T,U)
            values.append(value)
            if U==actual:
                for b,cs in rows.items():
                    need(b<=D and b not in S and cs&S,n,T,U,b,cs)
                    rows_checked+=1
                need(value<=sum((Q(1,a) for a in S if a<=D),Q(0)),
                     n,T,U,value,"prefix")
    L=min(values)
    prefix=sum((Q(1,a) for a in S if a<=D),Q(0))
    total=sum((Q(1,a) for a in S),Q(0))
    need(L<=prefix,n,T,"minimax")
    for F in (1,2,3):
        R={a for a in range(D+1,n) if all(p>F*a for p in factors(n-a))}
        for a in R:
            need(a in S and all(gcd(n-a,n-b)==1 for b in range(a)),
                 n,T,F,a,"deep forced/no shadow")
        need(L+sum((Q(1,a) for a in R),Q(0))<=total,
             n,T,F,"joint lower")
    return rows_checked,len(values),L

if __name__=="__main__":
    counts=[0,0,0]
    for n in range(3,66):
        S=scans(n)
        E=[a for a in range(1,n) if gcd(n-a,n)==1]
        for k in (1,2,3):
            if k==2 and n>38: continue
            if k==3 and n>16: continue
            for t in combinations(E,k):
                if any(gcd(n-a,n-b)>1 for a,b in combinations(t,2)): continue
                r,p,_=check(n,set(t),S)
                counts[0]+=1; counts[1]+=p; counts[2]+=r
    n=23; T={18}; S=scans(n)
    need(18 in S and supports(n,T,set(),18)=={3,8,13},"missed target support")
    need(supports(n,T,T,8)=={2,5},"accepted shadow support")
    _,_,L=check(n,T,S)
    need(L==Q(1,13) and L>Q(1,18),"strict minimax gain",L)
    # Falsifier to using only the all-selected branch: a joint impossible
    # profile can certify any cost from an empty support.
    n=11; T={7,8}
    need(5 in debts(n,T,T) and not supports(n,T,T,5),"empty joint support")
    need(not T<=scans(n),"profile impossible")
    print("PASS: target families, all profiles, actual debt rows:",*counts)
    print("PASS: n=23 strict 1/13 vs 1/18; n=11 impossible profile; deep additive controls")
