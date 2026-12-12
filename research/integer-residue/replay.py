"""Exact finite tests for the integer-residue theorem and extra-anchor roots.
All checks survive python -O. No claim about asymptotic stability.
"""
from math import gcd, isqrt, prod
from fractions import Fraction
from collections import defaultdict

def check(ok, msg):
    if not ok:
        raise AssertionError(msg)

def primes(D):
    s=bytearray(b'\1')*(D+1)
    s[:2]=b'\0\0'
    for p in range(2,isqrt(D)+1):
        if s[p]:
            s[p*p::p]=b'\0'*((D-p*p)//p+1)
    return [p for p in range(2,D+1) if s[p]]

def factors(n,ps):
    out=[]
    for p in ps:
        if p*p>n:
            break
        if n%p==0:
            out.append(p)
            while n%p==0:
                n//=p
    if n>1:
        out.append(n)
    return out

def direct(n,D,extra=False):
    S={0}
    for d in range(1,D+1):
        if extra and gcd(n-d,n+1)>1:
            continue
        if all(gcd(n-d,n-a)==1 for a in S):
            S.add(d)
    return S

def check_shift(n,D):
    S=direct(n,D)
    T=direct(n,D,True)
    shifted={d-1 for d in direct(n+1,D+1) if d>0}
    check(T==shifted,("shift",n,D))
    roots={d for d in S if gcd(n-d,n+1)>1}
    check(roots<=S-T,("root",n))
    for d in S^T:
        if d in roots:
            continue
        opposite=T-S if d in S else S-T
        check(any(a<d and gcd(n-d,n-a)>1 for a in opposite),
              ("ancestry",n,d))
    ps=factors(n+1,primes(isqrt(n+1)+1))
    w=lambda U:sum((Fraction(1,d) for d in U if d),Fraction())
    check(w(roots)<=sum((Fraction(1,p-1) for p in ps),Fraction()),
          ("root budget",n))
    return len(roots),len(S^T)

nr=nc=0
for n in range(2,3001):
    r,c=check_shift(n,isqrt(n-1))
    nr+=r;nc+=c
print(f"successor all-input checks=2999 direct_roots={nr} changed={nc}")

checks=0
for Y in (7,11,13,17,19,23):
    P=prod(primes(Y))
    for r in range(-6,9):
        n=P+r
        D=Y
        S=direct(n,D)
        if r>=2:
            for p in primes(D):
                if p>r and p+r<=D:
                    check(p+r in S,("positive",Y,r,p));checks+=1
        elif r<0:
            for p in primes(D-r):
                if p>-r and p+r<=D:
                    check(p+r in S,("negative",Y,r,p));checks+=1
        else:
            check(S==({0,1} if r==0 else {0,1,2}),("exception",Y,r,S))
            checks+=1
print(f"integer-residue forcing checks={checks}")

# A prime-event scan on the exact wheel: old and restricted rules
# use independent owner states. We retain chosen owners only to check
# the chronology of every changed offset, not to compute the other scan.
unit=10**12
def scan_primorial(Y,n):
    D=isqrt(n-1);ps=primes(D+1)
    hits=defaultdict(list)
    for p in ps:
        if p<=Y:continue
        if p>D//2:break
        r=n%p
        if not r%2:r+=p
        for d in range(r,D+1,2*p):
            if gcd(n,d)==1:
                hits[d].append(p)
    old={};new={};S={0};T={0};R=set()
    for d in range(1,D+1,2):
        if gcd(n,d)>1:continue
        P=hits[d]
        b=[old[p] for p in P if p in old]
        c=[new[p] for p in P if p in new]
        aok=not b
        bok=not c and gcd(d+1,n+1)==1
        if aok:
            S.add(d);old.update((p,d) for p in P)
        if bok:
            T.add(d);new.update((p,d) for p in P)
        if aok and not bok:
            if gcd(d+1,n+1)>1:
                R.add(d)
            else:
                check(any(a in T-S for a in c),("old ancestry",Y,d))
        if bok and not aok:
            check(any(a in S-T for a in b),("new ancestry",Y,d))
    if Y<=19:
        check(S==direct(n,D) and T==direct(n,D,True),("independent",Y))
    fac=factors(n+1,ps)
    def enclosure(U):
        return (sum(unit//d for d in U if d),
                sum((unit+d-1)//d for d in U if d))
    cap=sum((Fraction(1,p-1) for p in fac),Fraction())
    check(sum((Fraction(1,d) for d in R),Fraction())<=cap,("cap",Y))
    print(f"Y={Y} D={D} roots={len(R)} removed={len(S-T)} added={len(T-S)} "
          f"root_weight={enclosure(R)} changed_weight={enclosure(S^T)} "
          f"old_weight={enclosure(S)} restricted_weight={enclosure(T)} "
          f"root_cap_ceil={(cap.numerator*unit+cap.denominator-1)//cap.denominator}",flush=True)

n=1
for Y in (2,3,5,7,11,13,17,19,23,29,31,37):
    n*=Y
    if Y>=7:
        scan_primorial(Y,n)

def crt(residues):
    n,m=0,1
    for p,r in residues:
        n+=m*((r-n)*pow(m,-1,p)%p)
        m*=p
    return n+m

# Fixed exceptional-prime wheels, including selected and rejected centers.
count=smooth=0
for r in range(0,8):
    for M in (1,2,3,5,6,10,15,30):
        D=150
        ps=primes(D)
        n=crt((p,(r+1 if M%p==0 else r)%p) for p in ps)
        check(gcd(n-r,M)==1,("wheel",r,M))
        S=direct(n,D+r)
        if r in S:
            for d in S:
                if r<d<=D+r:
                    check(all(M%p==0 for p in factors(d-r,ps)),
                          ("smooth",r,M,d))
                    smooth+=1
        else:
            seen=set()
            for p in ps:
                if p<=max(r,M) or r+M*p>D:continue
                hit=[e for e in S if r<e<=r+M*p and (e-r)%p==0]
                check(len(hit)==1 and hit[0] not in seen,
                      ("wheel owner",r,M,p,hit))
                seen.add(hit[0]);count+=1
print(f"wheel checks: forced distinct owners={count} smooth offsets={smooth}")

# An engineered primorial multiple: unique direct root, then new p-owners.
# Small q only: the general proof uses CRT and Dirichlet, not this test.
for q,D in ((3,500),(5,2500),(7,500)):
    r=2*q-1;ps=primes(D+1)
    M=prod(p for p in ps if p<=r and p!=q)
    def residue(p):
        if p==2:return 0
        if p<=r and p!=q:
            return next(z for z in range(p) if z!=r%p and z!=p-1)
        return r%p
    n=crt((p,residue(p)) for p in ps)
    S=direct(n,D);T=direct(n,D,True)
    roots={d for d in S if gcd(n-d,n+1)>1}
    check(roots=={r} and r not in T,("unique root construction",q))
    check(gcd(n-r,M)==1,("constructed wheel",q))
    owners=set()
    for p in ps:
        if p<=max(r,M) or r+M*p>D:continue
        check(gcd(n-(r+M*p),n+1)==1,("eligible candidate",q,p))
        hit=[e for e in T if r<e<=r+M*p and (e-r)%p==0]
        check(len(hit)==1 and hit[0] not in owners,("restricted owner",q,p,hit))
        owners.add(hit[0])
    print(f"CRT root q={q} r={r} M={M} D={D} removed={len(S-T)} added={len(T-S)} distinct_wheel_owners={len(owners)}")
