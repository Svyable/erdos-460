"""Independent exact-history replay of the same-owner period-slope bridge."""
from collections import defaultdict
from math import gcd, isqrt
def require(ok, msg):
    if not ok:
        raise RuntimeError(msg)
def factors(n):
    out=[]
    d=2
    while d*d<=n:
        if n%d==0:
            out.append(d)
            while n%d==0:n//=d
        d+=1
    if n>1:out.append(n)
    return out
def scan(n):
    B=[0]
    for a in range(1,n):
        if all(gcd(n-a,n-b)==1 for b in B):B.append(a)
    own={}
    for b in B:
        for q in factors(n-b):
            require(q not in own,("double owner",n,q))
            own[q]=b
    return B,own
def inventory(n,J,R,own):
    by=defaultdict(list)
    for p in range(2,n+1):
        if factors(p)!=[p]:continue
        for j in range(min(J,n//p)):
            d=n%p+j*p
            if d>=own[p]:continue
            for q in factors(n//p-j):
                if q>J and R*q<p and 0<own[q]<d:
                    b=own[q]
                    require((d-b)%q==0,("progression",n,p,j,q))
                    k=(d-b)//q
                    require(0<k<p,("period",n,p,j,q))
                    by[b,p].append((q,j,d,k))
    out=defaultdict(list)
    for (b,p),rs in by.items():
        for q,i,d,k in rs:
            for s,j,e,l in rs:
                if q<s:
                    g=gcd(k,l)
                    u,v=k//g,l//g
                    require((u*q-v*s)%p==0,("normalized",n,b,p,q,s))
                    require(abs(d-e)==p*abs(i-j),("slot gap",n,b,p,q,s))
                    require(abs(i-j)%g==0,("period gcd slot",n,b,p,q,s))
                    if i!=j:require(g<J,("strict gcd cap",n,b,p,q,s))
                    if d==e:
                        require(q*s<=d-b,("zero gap",n,b,p,q,s))
                    out[b,q,s].append((p,i,j,d,e,k,l,u,v))
    return out
def run():
    totals=dict(endpoints=0,bundles=0,comparisons=0,codegrees=0,zero_gaps=0,nonzero=0,global_codegrees=0)
    for n in range(2,901):
        B,own=scan(n)
        totals["endpoints"]+=1
        for J,R in [(1,1),(2,1),(4,1),(8,2)]:
            for (b,q,s),rs in inventory(n,J,R,own).items():
                totals["bundles"]+=len(rs)
                totals["zero_gaps"]+=sum(d==e for p,i,j,d,e,k,l,u,v in rs)
                totals["nonzero"]+=sum(d!=e for p,i,j,d,e,k,l,u,v in rs)
                # Each q>J has one slot per target, hence each pair gives one row-pair.
                require(len(rs)==len({r[0] for r in rs}),("target duplication",n,b,q,s))
                for p,i,j,d,e,k,l,u,v in rs:
                    for r,ii,jj,dd,ee,kk,ll,uu,vv in rs:
                        if p>=r:continue
                        H=max(d,e)
                        if (u,v)==(uu,vv) and d!=e:
                            require(p*r<=H,("slope collision",n,b,q,s,p,r))
                        if i!=j:
                            require((u,v)!=(uu,vv),("global nonzero separation",n,b,q,s,p,r))
                        if H<min(q*s,p*r):
                            require((u,v)!=(uu,vv),("separation",n,b,q,s,p,r))
                        totals["comparisons"]+=1
                nonzero=[r for r in rs if r[1]!=r[2]]
                if nonzero:
                    U=max(r[5] for r in nonzero); V=max(r[6] for r in nonzero)
                    require(len({(r[7],r[8]) for r in nonzero})==len(nonzero),('global codegree injection',n,b,q,s))
                    require(len(nonzero)<=U*V,('global rectangle',n,b,q,s))
                    totals['global_codegrees']+=1
                # Restrict to common short window; choose dyadic target block.
                # The resulting family must have distinct normalized slopes.
                for P in [2**k for k in range(n.bit_length())]:
                    H=min(q*s-1,P*P-1,n-1)
                    sub=[r for r in rs if P<=r[0]<2*P and max(r[3],r[4])<=H]
                    if sub:
                        U=H//q; V=H//s
                        require(len({(r[7],r[8]) for r in sub})==len(sub),("injective",n,b,q,s,P))
                        require(len(sub)<=U*V,("rectangle",n,b,q,s,P))
                        totals["codegrees"]+=1
    B,own=scan(274)
    rs=inventory(274,4,1,own)[1,7,13]
    require(any(r==(17,2,3,36,53,5,4,5,4) for r in rs),"positive fixture p")
    require(any(r==(19,0,1,8,27,1,2,1,2) for r in rs),"positive fixture r")
    require(own[17]>53 and own[19]>53,"late fixture")
    B,own=scan(865)
    rs=inventory(865,1,1,own)[1,2,3]
    require(any(r==(11,0,0,7,7,3,2,3,2) for r in rs),"zero fixture p")
    require(any(r==(13,0,0,7,7,3,2,3,2) for r in rs),"zero fixture r")
    require(own[11]>7 and own[13]>7,"late zero fixture")
    require(all(totals[k]>0 for k in totals),("vacuous",totals))
    print("PASS",totals)
if __name__=="__main__":run()
