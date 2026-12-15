from fractions import Fraction as Q
from math import gcd, isqrt, prod


def check(ok, label):
    if not ok:
        raise AssertionError(label)


def factors(m):
    out=[]
    p=2
    while p*p<=m:
        if m%p==0:
            out.append(p)
            while m%p==0: m//=p
        p+=1
    if m>1: out.append(m)
    return out


def trace(n):
    D=isqrt(n-1)
    B=[]; O={}; fs={}; blockers={}
    for d in range(1,D+1):
        if gcd(d,n)!=1: continue
        ps=factors(n-d); fs[d]=ps
        hits=tuple(p for p in ps if p in O)
        direct=all(gcd(n-d,n-b)==1 for b in B)
        check(direct==(not hits),('direct greedy',n,d))
        if hits: blockers[d]=hits
        else:
            B.append(d)
            for p in ps:
                check(p not in O,'owner uniqueness'); O[p]=d
    return D,B,O,fs,blockers


def weight(ps):
    return sum((Q(1,p) for p in ps),Q(0))


def run(n):
    D,B,O,fs,W=trace(n)
    tests=0; goodslots=0
    P=2
    while 2*P<=D:
        for J in (1,2,4):
            H=2*J*P
            if H>D: continue
            for R in (1,2,4):
                L=max(2,(P+R-1)//R)
                K=0; power=1
                while power*L<n: power*=L; K+=1
                Qs={q for q,b in O.items() if P<=R*q and q<=H and b<=H}
                for b in B:
                    ps=[q for q in Qs if O[q]==b]
                    check(len(ps)<=K and (n-b)%prod(ps)==0,'product cap')
                pp=[p for p in range(P+1,2*P+1) if factors(p)==[p] and n%p]
                # Every high-blocker incidence counts once per (p,d,q).
                inc=Q(0)
                for q in Qs:
                    iq=Q(0)
                    for d in range(O[q]+q,H+1,q):
                        if d not in fs: continue
                        ps=[p for p in fs[d] if P<p<=2*P]
                        check(len(ps)<=K,'target factor cap')
                        iq+=weight(ps)
                    check(iq<=Q(2*J*K,q),('one blocker capacity',n,P,J,q))
                    inc+=iq
                check(inc<=2*J*K*weight(Qs),'aggregate incidence')
                bad=set()
                for p in pp:
                    early=p in O and O[p]<=H
                    high=False; candidates=[]
                    for j in range(J):
                        d=n%p+j*p
                        check(0<d<H and n-d==p*(n//p-j),'strict quotient hit')
                        if d not in fs: continue
                        candidates.append((j,d))
                        if any(R*q>=p for q in W.get(d,())): high=True
                    if early or high: bad.add(p)
                    else:
                        seen=set()
                        for j,d in candidates:
                            check(d in W and all(R*q<p and q!=p for q in W[d]),'good slot actual smaller blockers')
                            # Restrict to slots whose cofactors avoid primes <=J.
                            if all(q>J for q in factors(n//p-j)):
                                q=W[d][0]
                                check(q>J and (n//p-j)%q==0 and q not in seen,'distinct small blocker slots')
                                seen.add(q); goodslots+=1
                check(weight(bad)<=weight(Qs)+inc,'bad mass bound')
                for F in (1,2,5):
                    far={q for q in Qs if F*O[q]<q}; near=Qs-far
                    check(weight(far)<=Q(2*J*R*K,F),'far-root count')
                    S=sum((Q(1,b) for b in B if P<=R*F*b and b<=H and fs[b] and fs[b][0]<=F*b),Q(0))
                    check(weight(near)<=2*J*R*K*S,'near owner budget')
                    check(weight(bad)<=(1+2*J*K)*2*J*R*K*(Q(1,F)+S),'combined bad mass')
                    tests+=1
        P*=2
    return tests,goodslots


T=G=0
for n in list(range(2,301))+[2310,30030,510510]:
    t,g=run(n); T+=t; G+=g
D,B,O,fs,W=trace(397)
check(O[11]==1 and 11 in W[12] and 5 in fs[12] and 7 in fs[12], 'same-hit multi-target falsifier')
D,B,O,fs,W=trace(70)
check(O[3]==1 and 3*O[3]==3, 'root boundary equality')
# Exponent controls for the written bound, independent of floating logs.
alpha=Q(7,8); eta=Q(1,4)
check(4+eta-5*alpha==Q(-1,8),'relative error exponent')
check(2-4*alpha==Q(-3,2),'local weight exponent')
print(f'PASS {T} exact block budgets; {G} distinct small-blocker slot checks; multi-target and equality controls')
