"""Exact integer replay for OwnerWall.lean and written owner-wall note.
Run python3 -O research/owner-wall-check.py. No assertions stripped by -O.
"""
from math import gcd, isqrt, prod
from fractions import Fraction


def check(cond, msg):
    if not cond:
        raise AssertionError(msg)


def prime(n):
    return n >= 2 and all(n % i for i in range(2, isqrt(n)+1))


def primes(D):
    flag = bytearray(b'\x01')*(D+1)
    flag[:2] = b'\x00\x00'
    for p in range(2, isqrt(D)+1):
        if flag[p]:
            flag[p*p:D+1:p] = b'\x00'*((D-p*p)//p+1)
    return [p for p in range(2,D+1) if flag[p]]


def scan(n,D):
    out=[]; marks=[n]
    for a in range(1,min(n,D+1)):
        if all(gcd(n-a,m)==1 for m in marks):
            out.append(a); marks.append(n-a)
    return out


def crt(residues):
    n=0; mod=1
    for p,r in residues.items():
        n += mod*((r-n)*pow(mod,-1,p)%p)
        mod *= p
    return n+mod


def next_prime(Y):
    q=Y+1
    while not prime(q): q+=1
    return q


def windows():
    count=0; sharp=None; composite=0
    for n in range(4,50001,2):
        q=next(p for p in range(3,n+2,2) if prime(p) and n%p)
        out=scan(n,3*q)
        target=[1]+[a for a in range(2,min(n,3*q+1))
                    if gcd(a,n)==gcd(a-1,n-1)==1]
        check(out==target, ('window',n,q,out,target))
        for a in range(2,min(n,3*q+1)):
            if gcd(a,n)==1:
                check(prime(a) or (q==3 and a==9), ('composite',n,q,a))
                r=(a-1)//2
                check((gcd(a-1,n-1)>1)==(prime(r) and r>=q and (n-1)%r==0), ('half',n,q,a))
                composite+=not prime(a)
        count+=1
        a=3*q+2
        if sharp is None and a<n and gcd(a,n)==gcd(a-1,n-1)==1 and a not in scan(n,a):
            sharp=(n,q,a,scan(n,a))
    check(sharp==(14,3,11,[1,3,5,9]),sharp)
    print('second windows:',count,'eligible composite cases:',composite,'sharp:',sharp)


def masks():
    cases=0; old=0; forced=0
    for q in (3,5,7,11,13,17,19,23):
        ps=[p for p in primes(3*q) if q<=p<2*q]
        nxt=[p for p in primes(3*q) if 2*q<p<=3*q]
        for mask in range(1<<(len(ps)-1)):
            first={p:0 for p in primes(q-1)}
            for j,p in enumerate(ps):
                first[p]=ps[j+1]-p if mask>>j&1 else 1
            old+=1
            forced_zero=[a for a in nxt if prime((a-1)//2) and first.get((a-1)//2)==1]
            forced+=len(forced_zero)
            allowed=[a for a in nxt if a not in forced_zero]
            for mask2 in range(1<<len(allowed)):
                chosen=[a for j,a in enumerate(allowed) if mask2>>j&1]
                residues=first|{a:2 if a in chosen else 0 for a in nxt}
                n=crt(residues)
                check(n>3*q,('cutoff',n,q))
                target=sorted([1]+ps+chosen+([9] if q==3 else []))
                check(scan(n,3*q)==target,('mask',q,mask,mask2,scan(n,3*q),target))
                for i,p in enumerate(ps):
                    proper=any((n-p)%r==0 for r in primes(p))
                    check(proper==bool(mask<<1&(1<<i)),('first labels',q,mask,i))
                # Forcing comes from the old residue, not from an anchor zero.
                for a in forced_zero:
                    v=crt(residues|{a:2})
                    check(gcd(a,v)==1 and a not in scan(v,3*q),('forced',q,a,v))
                cases+=1
    print('old masks:',old,'compatible second-window extensions:',cases,'forced-zero incidences:',forced)


def powers():
    for k in range(1,7):
        n=8*16**k; D=isqrt(n-1); T=max(0,(D-3)//10)
        check(3 in scan(n,3),('owner',n))
        check(all(gcd(3+10*t,n)==1 and (n-3-10*t)%5==0 for t in range(1,T+1)),('power',k))
        S=10**12
        lo=sum(S//(3+10*t) for t in range(1,T+1))
        hi=sum((S+3+10*t-1)//(3+10*t) for t in range(1,T+1))
        print('power:',k,'strict cutoff:',D,'rejections:',T,'owner-normalized mass bounds (1e-12):',3*lo,3*hi)


def prime_factors(n):
    out=[]; p=2
    while p*p<=n:
        if n%p==0:
            out.append(p)
            while n%p==0: n//=p
        p+=1
    if n>1: out.append(n)
    return out


def bounded_height():
    for Y in (5,11,17,23,29,37,43,47):
        base=primes(Y); P=prod(base); q=next_prime(Y); p=next_prime(q)
        t=q*pow(P,-1,p)%p
        if t%q==0: t+=p
        n=t*P; D=isqrt(n-1); T=max(0,(D-q)//p)
        fs=sorted(set(base+prime_factors(t)))
        check(t<2*p and n%p==q and n%q!=0 and p not in fs,('CRT',Y,t,n))
        check(q in scan(n,q),('q',Y,n))
        terms=[(1,1)]
        for r in fs: terms += [(d*r,-sgn) for d,sgn in terms]
        data=[(d,sgn,(-q*pow(p,-1,d))%d if d>1 else 0) for d,sgn in terms]
        lo=Fraction(0); count=0; J=1; shells=0
        while 2*J-1<=T:
            c=sum(sgn*((2*J-1-r)//d-(J-1-r)//d) for d,sgn,r in data)
            check(0<=c<=J,('count',Y,J,c))
            if J<=10000:
                check(c==sum(gcd(q+p*j,n)==1 for j in range(J,2*J)),('IE',Y,J,c))
            lo += Fraction(c,q+p*(2*J-1)); count+=c; shells+=1; J*=2
        print('small multiplier:',Y,'t=',t,'q=',q,'p=',p,'shells=',shells,'covered=',count,
              'owner-normalized lower (1e-6):',int(q*lo*10**6))


def union_replay():
    S=10**12
    for Y in (5,11,17,23,29):
        n=prod(primes(Y)); D=isqrt(n-1)
        hits=[[] for _ in range(D+1)]
        for p in primes(D):
            if n%p==0: continue
            for a in range(n%p,D+1,p): hits[a].append(p)
        owner={}; acc=[]; rejects=0; max_mult=0; max_at=0; union_lo=union_hi=bound_lo=bound_hi=0
        owner_mass={}
        for a in range(1,D+1):
            if gcd(a,n)!=1: continue
            blockers=[p for p in hits[a] if p in owner]
            if not blockers:
                acc.append(a)
                for p in hits[a]: owner[p]=a
                continue
            rejects+=1; m=len(blockers)
            if m>max_mult: max_mult=m; max_at=a
            lo=S//a; hi=(S+a-1)//a
            union_lo+=lo; union_hi+=hi; bound_lo+=m*lo; bound_hi+=m*hi
            for b in set(owner[p] for p in blockers): owner_mass[b]=owner_mass.get(b,0)+lo
        if D<=10000: check(acc==scan(n,D),('scan',Y,acc))
        # Each prime witness is an earlier positive owner; anchor-blocked offsets excluded.
        mid_max=max((b*w for b,w in owner_mass.items() if b>1),default=0)
        print('union:',Y,'D=',D,'accepted=',len(acc),'eligible rejected=',rejects,'max blockers=',max_mult,'at=',max_at,
              'union bounds=',union_lo,union_hi,'prime union-bound sums=',bound_lo,bound_hi,'max positive owner ratio lower=',mid_max)


if __name__=='__main__':
    windows(); masks(); powers(); bounded_height(); union_replay()
