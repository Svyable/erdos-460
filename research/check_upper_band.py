"""Finite controls for UpperBand.lean and the two-variable sieve input."""
from math import gcd, isqrt
from fractions import Fraction
from itertools import combinations

def check(ok, context):
    if not ok:
        raise ValueError(context)

def least(m):
    return next((p for p in range(2,isqrt(m)+1) if m%p == 0), m)

def scan(n, anchor):
    prior = [n] if anchor else []
    result = set()
    for m in range(n-1,0,-1):
        if all(gcd(m,b)==1 for b in prior):
            prior.append(m)
            result.add(m)
    return result

def weight(n, marks):
    return sum((Fraction(1,n-m) for m in marks), Fraction())

def audit(n, A, L, D, F, greedy=True):
    block = {m for m in range(1,n) if L<=n-m<=D}
    deep = {m for m in block if m==1 or least(m)>F*(n-m)}
    selected = A & block
    fringe = selected - deep
    if greedy:
        check(deep<=selected and weight(n,selected)==weight(n,deep)+weight(n,fringe),
              (n,A,L,D,F))
    primes = set()
    for m in fringe:
        p=least(m)
        a=n-m
        j=a//p
        k=n//p-j
        check(m==p*k and (k==1 or least(k)>=p) and p not in primes,(n,m,p,j))
        check(p<=F*a and a==n%p+j*p,(n,m,a,p))
        primes.add(p)
    return deep,fringe

def check_intervals():
    # Exact half-open discrepancy input, including noncoprime d,e and wraparound.
    count=0
    for n in (30,210,2310):
        for d in range(1,7):
            for e in range(1,8):
                for v in range(1,12):
                    x=Fraction(n,d*v)
                    for j in range(5):
                        for l,r in [(0,1),(0,Fraction(1,2)),(Fraction(1,2),1)]:
                            t=x/e
                            r0=j%e
                            left=(int(x)%e==r0 and l<=x-int(x)<r)
                            right=(r0+l)/Fraction(e)<=t-int(t)<(r0+r)/Fraction(e)
                            check(left==right,(n,d,e,v,j,l,r))
                            count+=1
    return count

def main():
    for n in range(1,301):
        for b in (False,True):
            A=scan(n,b)
            for L,D in ((1,n-1),(2,isqrt(n-1)),(7,7),(8,7)):
                for F in (1,2,3,10):
                    audit(n,A,L,D,F)
    for n in range(2,12):
        for r in range(n):
            for group in combinations(range(1,n),r):
                if all(gcd(x,y)==1 for x,y in combinations(group,2)):
                    audit(n,set(group),1,n-1,3,False)
    check(169 in scan(210,True) and 169//least(169)==least(169), 'square')
    check(21 not in audit(22,scan(22,True),1,1,3)[0], 'equality')
    check(1 in audit(30,scan(30,True),29,29,100)[0], 'unit')
    check(least(6)==least(10)==2 and gcd(6,10)>1,'nonadmissible collision')
    check(2 in scan(4,False) and 2 not in scan(4,True), "anchor")
    print('PASS, both scans through 300, admissible subsets through 11,',
          check_intervals(),'floor-interval controls')
if __name__=='__main__':
    main()
