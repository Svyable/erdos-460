#!/usr/bin/env python3
"""Independent exact gcd and factor-reservation replays. No assert/native_decide."""
from fractions import Fraction
from functools import lru_cache
from math import gcd, isqrt, prod

def require(ok, msg):
    if not ok:
        raise ValueError(msg)

@lru_cache(None)
def factors(m):
    result=[]
    p=2
    while p*p<=m:
        if m%p==0:
            result.append(p)
            while m%p==0:
                m//=p
        p+=1
    if m>1:
        result.append(m)
    return tuple(result)

def primes(D):
    return [p for p in range(2,D+1) if factors(p)==(p,)]

def gcd_scan(n, anchored=True, D=None):
    D=min(n-1,D) if D is not None else n-1
    S=[0] if anchored and n>0 else []
    for d in range(1,D+1):
        if all(gcd(n-d,n-a)==1 for a in S):
            S.append(d)
    return S

def factor_scan(n,D):
    if n==0:
        return [],{}
    owner={p:0 for p in factors(n)}
    S=[0]
    for d in range(1,min(n-1,D)+1):
        fs=factors(n-d)
        if not any(p in owner for p in fs):
            S.append(d)
            owner.update((p,d) for p in fs)
    return S,owner

def weight(ds):
    return sum((Fraction(1,d) for d in ds if d>0),Fraction())

def least_omitted(n):
    p=2
    while factors(p)!=(p,) or n%p==0:
        p+=1
    return p

def data(n,D):
    S,owner=factor_scan(n,D)
    require(S==gcd_scan(n,True,D),("scanners",n,D))
    A=set(S)
    candidates=[d for d in range(1,min(D,n-1)+1) if gcd(n-d,n)==1]
    acc={}
    rej={}
    earlier={}
    allprev={}
    for d in candidates:
        prev=[a for a in candidates if a<d and gcd(n-d,n-a)>1]
        allprev[d]=prev
        if d in A:
            require(all(a in rej for a in prev),("selected clashes",n,d))
            acc[d]=1+max((rej[a] for a in prev),default=0)
        else:
            bs=[a for a in prev if a in A]
            require(bool(bs),("no actual blocker",n,d))
            earlier[d]=bs[0]
            rej[d]=min(acc[a] for a in bs)
    # Rebuild the peeling rounds independently of the rank recurrence.
    if n<=120:
        lo=set()
        up=set(candidates)
        def step(t):
            return {d for d in candidates if all(a not in t for a in allprev[d])}
        for k in range(1,max(acc.values(),default=0)+1):
            lo=step(up)
            up=step(lo)
            require(lo=={d for d,r in acc.items() if r<=k},("lower",n,k))
            require(A.intersection(candidates)<=up,("upper",n,k))
    return S,owner,candidates,acc,rej,earlier,allprev

def check_history(n,D):
    S,owner,cand,acc,rej,earlier,allprev=data(n,D)
    q=least_omitted(n)
    paths=0
    links=0
    for end,rank in acc.items():
        k=rank-1
        if k==0:
            continue
        xs=[]
        d=end
        for depth in range(k,0,-1):
            options=[r for r in allprev[d] if r in rej and rej[r]>=depth]
            require(bool(options),("no rejected child",n,d,depth))
            r=options[0]
            a=earlier[r]
            require(acc[a]>=depth,("earliest rank",n,d,r,a))
            p=min(factors(gcd(n-a,n-r)))
            s=min(factors(gcd(n-d,n-r)))
            require(owner[p]==a and owner[s]==d and p!=s,("real labels",n,d))
            require(all(gcd(n-r,n-b)==1 for b in S if 0<b<a),("earliest",n,r))
            stride=2 if n%2==0 else 1
            require(stride*p<=r-a and stride*s<=d-r,("gaps",n,r))
            xs.append((a,r,d,p,s))
            d=a
        P=[x[3] for x in xs]
        Q=[x[4] for x in xs]
        require(len(set(P))==len(P) and len(set(Q))==len(Q),("two streams",n,end))
        require(Q[0] not in P,("terminal",n,end))
        for i,x in enumerate(xs):
            for y in xs[i+1:]:
                require(y[0]<x[0] and gcd(n-x[1],n-y[0])==1,("triangle",n,end,x,y))
            for y in xs:
                if x[3]==y[4]:
                    require(x[0]==y[2],("cross repeat",n,end))
        if n%2==0:
            require(all(p>=q and p%2 for p in P+Q),("wheel",n,end))
            require(1+2*sum(P)+2*sum(Q)<=end,("gap sum",n,end))
            require(5+4*(q*k+k*(k-1))<=end,("enhanced depth",n,end,k))
        paths+=1
        links+=k
    return paths,links

def graph(n):
    S=gcd_scan(n)
    R=[r for r in range(1,n) if r not in S and gcd(n-r,n)==1]
    prev={r:[a for a in S if 0<a<r and gcd(n-r,n-a)>1] for r in R}
    nxt={r:[b for b in S if r<b and gcd(n-r,n-b)>1] for r in R}
    return S,R,prev,nxt

def reuse(n):
    S,R,prev,nxt=graph(n)
    for b in S[1:]:
        for p in factors(n-b):
            left=[r for r in R if r<b and (n-r)%p==0 and prev[r]]
            right=[s for s in R if s>b and (n-s)%p==0 and nxt[s]]
            if left and right:
                r,s=left[0],right[0]
                return (prev[r][0],r,b,s,nxt[s][0],p)

def bad_triangle(n):
    S,R,prev,nxt=graph(n)
    for r in R:
        for a in prev[r]:
            for b in nxt[r]:
                for s in R:
                    if s>b and a in prev[s] and b in prev[s] and nxt[s]:
                        return (a,r,b,s,nxt[s][0])

def first(fun,last,even=False):
    for n in range(2,last+1):
        if even and n%2:
            continue
        z=fun(n)
        if z is not None:
            return n,z

def main():
    paths=links=joint=0
    for n in range(2,401):
        S,owner=factor_scan(n,n-1)
        require(S==gcd_scan(n),("direct",n))
        U=gcd_scan(n+1,False)
        require(U==[d+1 for d in S],("shift",n))
        W=weight(S)
        WU=weight(U)
        require(W<=2*WU and WU<=W+1,("shift mass",n))
        require(WU==1+sum((Fraction(1,d+1) for d in S[1:]),Fraction()),("shift exact",n))
        for p in primes(n):
            require(p in owner and owner[p]<=n-p,("deadline",n,p))
        for d in range(1,n):
            require((d not in S)==any(owner[p]<d for p in factors(n-d)),("claim",n,d))
        forced=[d for d in range(1,n) if d*d<n and all(p>d for p in factors(n-d))]
        require(set(forced)<=set(S),("forced",n))
        for L in (0,1,2,7,isqrt(n),n):
            for F in (1,2,5):
                lo=[d for d in S if 0<d<L]
                deep=[d for d in range(max(1,L),n) if d*d<n and
                      all(p>F*d for p in factors(n-d))]
                fringe=[d for d in S if d>0 and d>=L and d not in deep]
                require(set(deep)<=set(S) and not set(lo).intersection(deep),("deep",n,L,F))
                require(weight(lo)+weight(deep)+weight(fringe)==W,("joint",n,L,F))
                joint+=1
        C=(W.numerator+W.denominator-1)//W.denominator
        for D in (1,2,isqrt(n),n):
            require(sum(0<d<=D for d in S)<=C*D,("count floor",n,D))
        p,l=check_history(n,n-1)
        paths+=p;links+=l
    for Y in (5,7,11,13,17,19):
        n=prod(primes(Y))
        D=min(isqrt(n-1),1200)
        p,l=check_history(n,D)
        paths+=p;links+=l
    for D in (1,2,5,11,17,31):
        P=prod(primes(D))
        for N in (0,1,100,10**6):
            n=P*(N+D+1)
            require(n>N and n>D and gcd_scan(n,True,D)==[0,1],("killed prefix",D,N))
    a=first(reuse,73)
    b=first(reuse,116,True)
    c=first(bad_triangle,173)
    e=first(bad_triangle,368,True)
    require(a and a[0]==73 and b and b[0]==116,("reuse minimal",a,b))
    require(c and c[0]==173 and e and e[0]==368,("triangle minimal",c,e))
    alt=[0,2,3,4]
    require(all(gcd(5-a,5-b)==1 for i,a in enumerate(alt) for b in alt[i+1:]),
            "feasible")
    require(any(gcd(4,5-a)>1 for a in alt if a!=1),"maximal feasible")
    require(gcd_scan(5)!=alt,"greedy differs")
    require(2*2<10 and 2 not in gcd_scan(10),"F=0 falsifier")
    print("anchors",399,"primorial prefix controls",6,"paths",paths,"links",links,"joint partitions",joint)
    print("minimum cross-stream reuse:",a,"even:",b)
    print("minimum arbitrary-blocker triangle failure:",c,"even:",e)
    print("feasible maximal but nongreedy n=5:",alt,"actual",gcd_scan(5))
    print("24 explicit prefix-killing endpoints; F=0, unit, strict-square boundaries checked")

if __name__=="__main__":
    main()
