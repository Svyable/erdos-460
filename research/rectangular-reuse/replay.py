#!/usr/bin/env python3
"""Exact finite controls for the actual anchored reuse falsifier.

Uses only integer arithmetic and a direct chronological gcd scan.
No assertion is disabled by python -O.
"""
from math import gcd, isqrt

def require(condition, msg):
    if not condition:
        raise AssertionError(msg)

def scan(n, H):
    require(0 <= H < n, "strict cutoff")
    S = []
    for d in range(H+1):
        if all(gcd(n-d,n-b)==1 for b in S):
            S.append(d)
    return S

def prefix_ok(n,H,S):
    return all((d in S)==all(gcd(n-d,n-b)==1 for b in S if b<d)
               for d in range(H+1))

def row(n,d,S):
    return [(b,gcd(n-d,n-b)) for b in S if b<d and gcd(n-d,n-b)>1]

def prime(p):
    return p>1 and all(p%r for r in range(2,isqrt(p)+1))

def crt(residues):
    n,M=0,1
    for p,r in residues:
        require(gcd(p,M)==1,"CRT coprimality")
        n+=M*((r-n)*pow(M,-1,p)%p)
        M*=p
    return n,M

N,H=9307236,239
P=(83,89)
ROWS=((83,31,5),(83,197,7),(89,61,5),(89,239,7))
EXPECTED=[0,1,5,7,13,17,19,23,25,35,37,47,49,53,55,65,67,73,77,79,
          83,89,95,97,109,115,119,139,145,149,157,163,167,173,175,
          187,193,203,205,209,215,223,227,233]

def run():
    n0,M=crt([(2,0),(3,0),(5,1),(7,1),(83,31),(89,61)])
    require((n0,M)==(1550886,1551270),"base CRT")
    require(N==n0+5*M,"pinned lift")
    S=scan(N,H)
    require(S==EXPECTED and prefix_ok(N,H,S),"exact prefix")
    require(H*H<N,"square cutoff")
    require(len({d for _,d,_ in ROWS})==len(ROWS),"distinct rows")
    require(all(prime(p) for p in P+(5,7)),"prime labels")
    require(all(all((N-b)%p for b in S) for p in P),"target delay")
    for p,d,q in ROWS:
        require(gcd(N-d,N)==1,"anchor eligibility")
        require((N-d)%p==0 and (N-d)%q==0,"both incidences")
        require(d not in S and row(N,d,S)==[(1,q)],"unique blocker")
        require((N-d)%2 and (N-d)%3,"cofactor rough through 3")
    # Complete target windows: intermediate hits are rejected by anchor.
    for p,a in ((83,31),(89,61)):
        hits=[d for d in range(H+1) if (N-d)%p==0]
        require(hits==[a,a+p,a+2*p],"all target hits")
        require(gcd(N-a-p,N)>1,"middle anchor rejection")
    # Fake pairwise histories do not pass the chronological checker.
    fake=[b for b in S if b!=1]
    require(all(gcd(N-a,N-b)==1 for i,a in enumerate(fake) for b in fake[:i]),
            "pairwise fake control")
    require(not prefix_ok(N,H,fake),"reject fake prefix")
    # Perturb only n; actual blocker pattern must fail.
    S2=scan(N+1,H)
    require(any(row(N+1,d,S2)!=[(1,q)] for _,d,q in ROWS),"perturbation")
    require(scan(1,0)==[0] and scan(2,1)==[0,1],"strict boundary")
    # Search the small CRT lifts independently: first hit matching the
    # stronger full-row conditions is the pinned lift.
    for i in range(6):
        n=n0+i*M
        s=scan(n,H)
        good=(all(gcd(n-d,n)==1 and row(n,d,s)==[(1,q)] for _,d,q in ROWS)
              and all(all((n-b)%p for b in s) for p in P))
        require(good==(i==5),"first lift search")
    print("exact rectangular witness:",N,H,"selected",len(S))
    print("targets, rows, unique blockers:",ROWS)
    print("full-prefix, six CRT lifts, boundary, perturbation, fake-history controls passed")

if __name__=="__main__":
    run()
