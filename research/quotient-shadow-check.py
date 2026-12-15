"""Independent exact replay for QuotientShadow.lean. Works under -O."""
from math import gcd, isqrt, prod


def check(ok, msg):
    if not ok:
        raise AssertionError(msg)


def scan(n, D):
    a = []
    for r in range(1, D+1):
        if gcd(n-r,n)==1 and all(gcd(n-r,n-b)==1 for b in a):
            a.append(r)
    return a


def prime(k):
    return k>=2 and all(k%d for d in range(2,isqrt(k)+1))


def rough(k,r):
    return all(k%d for d in range(2,min(r,k)+1))


def check_anchor(n):
    D=isqrt(n-1)
    B=scan(n,D)
    selected=set(B)
    quotients={}
    divisors=blocks=anchor=positive=composite_factors=0
    rough_miss=None
    for a in B:
        m=n-a
        for d in range(2,D+1):
            if m%d: continue
            divisors+=1
            composite_factors+=not prime(d)
            check(gcd(d,n)==1,('anchor factor',n,a,d))
            check(all(gcd(d,n-b)==1 for b in B if b<a),('unreserved',n,a,d))
            K=(a-1)//d
            if K:
                blocks+=1
            for j in range(1,K+1):
                r=a-d*j; k=m//d+j
                check(r not in selected and d*k==n-r,('predecessor',n,a,d,j))
                check(k>=D and not prime(k),('prime shadow',n,a,d,j,k))
                check(k not in quotients,('overlap',n,a,d,j,k,quotients.get(k)))
                quotients[k]=(d,r)
                candidates=[(b,gcd(k,n-b)) for b in [0]+B if b<r and gcd(k,n-b)>1]
                check(bool(candidates),('quotient witness',n,a,d,j,k))
                for b,q in candidates:
                    check(1<q<=r-b and gcd(q,d)==1,('bad witness',n,a,d,j,b,q))
                if candidates[0][0]==0: anchor+=1
                else: positive+=1
            if a>d:
                r=n%d
                check(0<r<d and not rough(n//d,r),('first quotient',n,a,d,r))
            if prime(d):
                r=n%d
                check(r>0,('first residue',n,a,d))
                # Roughness is a sufficient deadline, not necessary for actual acquisition.
                for j in range(3):
                    t=r+j*d; k=n//d-j
                    if t>D: break
                    if rough(k,t):
                        check(a<=t,('deadline',n,a,d,t))
                if a==r and not rough(n//d,r) and rough_miss is None:
                    rough_miss=(n,a,d,n//d)
    # The stronger ordering says all shadow quotients for smaller d are larger.
    rows=sorted((d,k) for k,(d,r) in quotients.items())
    for (d,k),(e,l) in zip(rows,rows[1:]):
        if d<e:
            check(min(v for f,v in rows if f==d)>max(v for f,v in rows if f==e),('order',n,d,e))
    return divisors,blocks,len(quotients),anchor,positive,composite_factors,rough_miss


def main():
    totals=[0]*6; miss=None
    for n in range(2,5001):
        row=check_anchor(n)
        for i,x in enumerate(row[:6]): totals[i]+=x
        if miss is None and row[6]: miss=row[6]
    for Y in (5,7,11,13,17,19):
        n=prod(p for p in range(2,Y+1) if prime(p))
        row=check_anchor(n)
        for i,x in enumerate(row[:6]): totals[i]+=x
        print('primorial',Y,'D',isqrt(n-1),'divisors, blocks, shadows, anchor, positive, composite factors:',row[:6])
    check(miss is not None, 'missing roughness counterexample')
    print('anchors:',4999+6)
    print('divisors, nonempty blocks, distinct shadow points, anchor witnesses, positive witnesses, composite factors:',tuple(totals))
    print('prompt prime without rough cofactor:',miss)


if __name__=='__main__': main()
