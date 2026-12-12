"""Exact replay for WeightedShadow.lean (including python -O)."""
from math import gcd, isqrt, prod
from collections import defaultdict

S=10**12
KS=(1,2,4,8)


def check(ok, msg):
    if not ok:
        raise AssertionError(msg)


def primes(D):
    if D<2:
        return []
    a=bytearray(b'\1')*(D+1)
    a[0]=a[1]=0
    for p in range(2,isqrt(D)+1):
        if a[p]:
            a[p*p:D+1:p]=b'\0'*((D-p*p)//p+1)
    return [p for p in range(2,D+1) if a[p]]


def gcd_scan(n,D):
    B=[]
    for a in range(1,D+1):
        if gcd(n,n-a)==1 and all(gcd(n-a,n-b)==1 for b in B):
            B.append(a)
    return B


def reserved_scan(n,D):
    # Only primes <= D can block an offset in this prefix.
    hits=[[] for _ in range(D+1)]
    for p in primes(D):
        for a in range(n%p,D+1,p):
            hits[a].append(p)
    owned={p:0 for p in hits[0]}
    B=[]
    for a in range(1,D+1):
        if not any(p in owned for p in hits[a]):
            B.append(a)
            for p in hits[a]:
                owned[p]=a
    return B


def factor_pairs(n,D,B):
    # Full divisor enumeration, not only primes.
    for a in B:
        for d in range(2,D+1):
            if (n-a)%d==0:
                yield a,d


def verify(n):
    D=isqrt(n-1)
    B=reserved_scan(n,D)
    if n<=5000 or D<=3200:
        check(B==gcd_scan(n,D),('independent scans',n))
    Bset=set(B)
    L=list(factor_pairs(n,D,B))
    rows={}
    for K in KS:
        raw=set(); positive=set(); anchor=set()
        delayed=0; lhs=0; poslhs=0
        all_prime_weight=0; missed_prime_weight=0
        for a,d in L:
            if a<=K*d: continue
            delayed+=1
            lhs+=K*(S//d)
            for i in range(K):
                k=n//d-i
                r=n%d+d*i
                check(0<r<a and d*k==n-r and n-D<d*k<n,('first hit',n,a,d,K,i))
                check(r not in Bset,('rejected',n,r,a,d))
                check(k not in raw,('global overlap',n,K,a,d,k))
                raw.add(k)
                check(S//d<=S*k//(n-D),('tariff',n,a,d,k))
                # The removed divisor is unreserved; a blocker divides the quotient.
                check(gcd(d,n)==1,('anchor d',n,d))
                if gcd(k,n)==1:
                    positive.add(k)
                    poslhs+=S//d
                    qs=[(b,gcd(k,n-b)) for b in B if b<r and gcd(k,n-b)>1]
                    check(bool(qs),('positive witness missing',n,a,d,r,k))
                    for b,q in qs:
                        check(q<=r-b and gcd(q,d)==1,('positive witness',n,a,d,r,b,q))
                else:
                    anchor.add(k)
                    q=gcd(k,n)
                    check(1<q<=r and gcd(q,d)==1,('anchor witness',n,r,d,q))
        check(len(raw)==K*delayed,('length',n,K))
        check(raw==anchor|positive and not anchor&positive,('split',n,K))
        rhs=sum(S*k//(n-D) for k in raw)
        posrhs=sum(S*k//(n-D) for k in positive)
        check(lhs<=rhs and poslhs<=posrhs,('budgets',n,K,lhs,rhs,poslhs,posrhs))
        rows[K]=(delayed,len(raw),len(positive),lhs,rhs,poslhs,posrhs)
    return rows


def main():
    totals=defaultdict(lambda:[0]*7)
    for n in range(2,5001):
        for K,row in verify(n).items():
            for i,x in enumerate(row): totals[K][i]+=x
    print('consecutive anchors:',4999)
    for K,row in totals.items(): print('K',K,'totals',row)
    for Y in (5,7,11,13,17,19,23):
        n=prod(primes(Y))
        print('primorial',Y,'n',n,'D',isqrt(n-1),'rows',verify(n))
    print('PASS: exact scaled budgets, distinct quotients, anchor/positive split')


if __name__=='__main__':
    main()
