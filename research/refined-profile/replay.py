"""Exact independent replay of refined target-profile certificates."""
from itertools import combinations
from fractions import Fraction as F
from math import gcd, isqrt


def need(ok, *args):
    if not ok:
        raise AssertionError(args)


def subsets(s):
    s = sorted(s)
    return (set(c) for k in range(len(s)+1) for c in combinations(s,k))


def eligible(n,D):
    return {b for b in range(1,min(n,D+1)) if gcd(n-b,n)==1}


def safe(n,U,b):
    return all(t==b or gcd(n-b,n-t)==1 for t in U)


def compatible(n,U):
    return all(safe(n,U,b) for b in U)


def earlier(n,U,b):
    return any(c<b and gcd(n-b,n-c)>1 for c in U)


def debts(n,D,T,U):
    return {b for b in eligible(n,D)
            if (b in T-U or not safe(n,U,b)) and not earlier(n,U,b)}


def support(n,D,T,U,b):
    return {c for c in eligible(n,D)-T
            if c<b and safe(n,U,c) and gcd(n-b,n-c)>1}


def mass(A):
    return sum((F(1,a) for a in A),F(0))


def certificate(n,D,T,U):
    rows={b:support(n,D,T,U,b) for b in debts(n,D,T,U)}
    for b,cs in sorted(rows.items()):
        if not cs:
            return {b:F(n)}
    cap={c:F(1,c) for c in eligible(n,D)-T}
    w={}
    for b in sorted(rows,key=lambda b:(max(rows[b]),b)):
        w[b]=min(cap[c] for c in rows[b])
        for c in rows[b]:
            cap[c]-=w[b]
    return w


def verify(n,D,T,U,w):
    Q=debts(n,D,T,U)
    need(set(w)<=Q and all(v>=0 for v in w.values()),n,D,T,U,w,"debt")
    for c in range(1,n):
        if c not in T:
            load=sum((v for b,v in w.items() if c in support(n,D,T,U,b)),F(0))
            need(load<=F(1,c),n,D,T,U,c,load,"capacity")


def factors(m):
    out=set()
    d=2
    while d*d<=m:
        if m%d==0:
            out.add(d)
            while m%d==0:
                m//=d
        d+=1
    if m>1:
        out.add(m)
    return out


def scan(n):
    B=[0]
    E=[0]
    used=factors(n)
    for a in range(1,n):
        if all(gcd(n-a,n-b)==1 for b in B):
            B.append(a)
        fs=factors(n-a)
        if not used&fs:
            E.append(a)
            used|=fs
    need(B==E,n,"dual actual scan")
    return set(B[1:])


def refine(n,D,T,T2,U2,w):
    U=U2&T
    V=U2-T
    # This is the exact theorem's restriction, not reoptimizing.
    retired={b for b in w if support(n,D,T,U,b)&V}
    w2={b:v for b,v in w.items() if b not in retired}
    verify(n,D,T2,U2,w2)
    lost=sum((w[b] for b in retired),F(0))
    need(lost<=mass(V),n,D,T,T2,U2,w,lost,"retirement")
    need(mass(U)+sum(w.values())<=mass(U2)+sum(w2.values()),
         n,D,T,T2,U2,w,w2,"monotonic transport")
    for b in w2:
        need(support(n,D,T2,U2,b)<=support(n,D,T,U,b),
             n,D,T,T2,U2,b,"support shrinkage")
    return len(retired),int(lost>0)


if __name__=="__main__":
    profiles=transports=retirements=positive_retirements=wrong=full=joint=0
    for n in range(3,23):
        D=min(n-1,11)
        E=eligible(n,D)
        actual=scan(n)
        P={a for a in actual if a<=D}
        for k in range(min(3,len(E))+1):
            for t in combinations(sorted(E),k):
                T=set(t)
                Ls=[]
                for U in subsets(T):
                    if not compatible(n,U):
                        continue
                    w=certificate(n,D,T,U)
                    verify(n,D,T,U,w)
                    profiles+=1
                    value=mass(U)+sum(w.values())
                    Ls.append(value)
                    if U==T&actual:
                        for b in debts(n,D,T,U):
                            need(support(n,D,T,U,b)&actual,n,D,T,U,b,"actual debt")
                        need(value<=mass(P),n,D,T,U,value,"actual bound")
                    for x in T:
                        T0=T-{x}
                        w0=certificate(n,D,T0,U&T0)
                        verify(n,D,T0,U&T0,w0)
                        r,p=refine(n,D,T0,T,U,w0)
                        transports+=1
                        retirements+=r
                        positive_retirements+=p
                L=min(Ls)
                for F0 in (1,2,3):
                    R={a for a in range(D+1,n)
                       if all(p>F0*a for p in factors(n-a))}
                    need(R<=actual and L+mass(R)<=mass(actual),
                         n,D,T,F0,"same endpoint deep")
                    joint+=1
        if n<=18:
            vals=[]
            for U in subsets(E):
                if not compatible(n,U):
                    continue
                w=certificate(n,D,E,U)
                verify(n,D,E,U,w)
                vals.append(mass(U)+sum(w.values()))
                full+=1
                if U!=P:
                    need(any(not support(n,D,E,U,b) for b in debts(n,D,E,U)),
                         n,D,U,P,"wrong full profile")
                    wrong+=1
                else:
                    need(not debts(n,D,E,U),n,D,"exact correct profile")
            need(min(vals)==mass(P),n,D,vals,mass(P),"terminal exactness")
    # Kernel fixture, independently checked: a conflicting inventory
    # certifies 1/2, while every old compatible subinventory is weaker.
    n,D,T=11,10,{5,8}
    need(not compatible(n,T),"conflicting")
    vals=[]
    for U in subsets(T):
        if compatible(n,U):
            w=certificate(n,D,T,U)
            verify(n,D,T,U,w)
            vals.append(mass(U)+sum(w.values()))
    need(min(vals)==F(1,2),"strict gain")
    need(3 in support(11,10,{5},set(),5),"old ceiling 1/3")
    need(5 in support(11,10,{8},set(),8),"old ceiling 1/5")
    # Falsifier: naive debt creation for every rejected target gives an
    # impossible external obligation even for the actual profile.
    U={2}; T={2,8}
    need(scan(11)&T==U and earlier(11,U,8)
         and not support(11,10,T,U,8)
         and 8 not in debts(11,10,T,U),"internal payment necessary")
    # A genuine shadow occurs AFTER the first proposed target.
    U=T={2,8}
    need(scan(13)&T==U and 3 in debts(13,12,T,U)
         and support(13,12,T,U,3)=={1},"interleaved shadow")
    print("PASS: profiles, refinements, retired rows, positive retirement events:",
          profiles,transports,retirements,positive_retirements)
    print("PASS: full profiles, wrong profiles, same-n deep checks:",full,wrong,joint)
    print("PASS: n=11 strict gain and internal-payment falsifier; n=13 interleaved shadow")
