#!/usr/bin/env python3
"""Independent exact gcd replay of the residual-hyperbola inequalities."""
from math import gcd, isqrt
from collections import defaultdict

def check(ok, msg):
    if not ok:
        raise RuntimeError(msg)

def main():
    N=400
    spf=list(range(N+1))
    for p in range(2,isqrt(N)+1):
        if spf[p]==p:
            for m in range(p*p,N+1,p):
                if spf[m]==m: spf[m]=p
    F=[frozenset() for _ in range(N+1)]
    for m in range(2,N+1):
        p=spf[m]
        F[m]=F[m//p] | {p}
    primes=[p for p in range(2,N+1) if spf[p]==p]
    counts=defaultdict(int)
    cases={}
    for n in range(2,N+1):
        S=[]
        tau={}
        for d in range(n):
            if all(gcd(n-d,n-a)==1 for a in S):
                S.append(d)
                for p in F[n-d]:
                    check(p not in tau, ("duplicate owner",n,p))
                    tau[p]=d
        check(all(p in tau for p in primes if p<=n), ("missing",n))
        for J in range(2,9):
            for Z in (1,2,3,5):
                groups=defaultdict(list)
                for p in primes:
                    if p>n: break
                    if p<=Z: continue
                    for j in range(min(J,n//p)):
                        d=n%p+j*p
                        c=n//p-j
                        if not 0<d<tau[p] or any(r<=Z for r in F[c]):
                            continue
                        for q in F[c]:
                            if q<=Z or q<J or not 0<tau[q]<d: continue
                            t=c//q
                            groups[q].append((p,d,t))
                for q,rows in groups.items():
                    rows.sort()
                    b=tau[q]
                    small=[x for x in rows if J*x[0]*x[0]<=n]
                    if len(small)>=2:
                        P=small[0][0]
                        K=len(small)
                        check(P*q*(Z+K-1)+b<n, ("heavy",n,J,Z,q,small))
                        counts["heavy_list"]+=1
                    for i,(p,d,t) in enumerate(rows):
                        counts["row"]+=1
                        check(n==p*q*t+d and d<J*p and b<d<tau[p], ("row",n))
                        check(t==1 or t>Z, ("rough",n))
                        check(n//(q*t+J)<p<=(n-b-1)//(q*t), ("carrier",n))
                        # Exact carrier converse for every target in the bounded
                        # interval; this is arithmetic, not a grant of legality.
                        for a in (p,p-1,p+1):
                            if a<=0: continue
                            v=n-a*q*t
                            check((b<v<J*a) ==
                                (n//(q*t+J)<a<=(n-b-1)//(q*t)),("iff",n,a))
                        for r,e,s in rows[i+1:]:
                            check(p<r, ("target reused",n,J,Z,q))
                            counts["pair"]+=1
                            if t<=s:
                                check((r-p)*n<J*p*r, ("inversion",n))
                                counts["inversion"]+=1
                            if t==s:
                                check((r-p)*q*t<J*p, ("equal",n))
                                counts["equal"]+=1
                            if J*r*r<=n:
                                check(t>s, ("height",n))
                                counts["height"]+=1
                            if n<=p*q*(Z+1)+b:
                                check(t==s==1, ("unit",n))
                                check(J*r*r>n, ("no pair",n))
                                counts["unit_pair"]+=1
                    if (n,J,Z,q)==(40,3,2,3):
                        check((7,19,1) in rows and (11,7,1) in rows, ("fixture40",rows))
                        cases[40]=(b,tau[7],tau[11])
                    if (n,J,Z,q)==(199,2,2,3):
                        check((5,4,13) in rows and (7,10,9) in rows, ("fixture199",rows))
                        cases[199]=(b,tau[5],tau[7])
    check(set(cases)=={40,199}, ("missing fixtures",cases))
    check(cases[40]==(1,33,29),("actual40",cases))
    print("PASS actual endpoints 2..400",dict(sorted(counts.items())))
    print("Actual controls (owner,target acquisitions):",cases)

if __name__=="__main__":
    main()
