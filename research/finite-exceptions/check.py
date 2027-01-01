"""Independent scans with exact decisions. Reported decimal sums are diagnostics only."""
from fractions import Fraction as F
from math import gcd, isqrt, prod, fsum
from array import array
from collections import Counter

def require(condition):
    if not condition:
        raise ArithmeticError("control failed")

def least_factors(B):
    f = array('I',range(B+1))
    for q in range(2,isqrt(B)+1):
        if f[q]==q:
            for x in range(q*q,B+1,q):
                if f[x]==x:
                    f[x]=q
    return f

def rows(c,B,f):
    # For odd a != c, odd prime divisors of n-a up to B
    # are exactly the odd prime divisors of |a-c| when c <= B.
    # Even a>0 always conflicts with the anchor at zero.
    def odd_factors(x):
        while x>1:
            q=f[x]
            if q!=2:
                yield q
            while x%q==0:
                x//=q
    used=set(odd_factors(c))
    for a in range(1,B+1):
        if a%2==0 or a==c:
            yield a,False,False
            continue
        divisors=list(odd_factors(abs(c-a)))
        chosen=used.isdisjoint(divisors)
        if chosen:
            used.update(divisors)
        yield a,chosen,all(q>a for q in divisors)

def small(f):
    count=0
    for c in range(3,42,2):
        for B in range(c,86):
            n=c+prod(p for p in range(3,B+1) if f[p]==p)
            if n<=B:
                n+=2*prod(p for p in range(3,B+1) if f[p]==p)
            require(B<n and n%2==0)
            earlier=[0]
            for a,chosen,rough in rows(c,B,f):
                actual=all(gcd(n-b,n-a)==1 for b in earlier)
                if actual:
                    earlier.append(a)
                require(actual==chosen)
                require(rough==all((n-a)%d for d in range(2,a+1)))
                count+=1
    print("literal gcd scan decisions",count)

def large(c,B,f):
    tally=Counter()
    composite=[]
    rough_weights=[]
    for a,chosen,rough in rows(c,B,f):
        if rough:
            require(chosen)
            rough_weights.append(1/a)
        if a<=c:
            continue
        d=a-c
        require(rough==(d>1 and d&(d-1)==0))
        if f[a]==a:
            q=f[d//2]
            if q==2:
                x=d//2
                while x%2==0:
                    x//=2
                q=f[x]
            require(q>2 and 2*q<a and d%q==0 and c%a!=0)
            tally['blocked_primes']+=1
        if a>3*c:
            p=d//2
            require((chosen and not rough)==(d%2==0 and f[p]==p))
            tally['classified']+=1
            if chosen and not rough and a%3==0:
                require(f[a]!=a)
                composite.append(1/a)
    print("c",c,"cutoff",B,dict(tally),"rough prefix",round(fsum(rough_weights),10),
          "proper selected multiples of 3 beyond 3c",len(composite),"weight",round(fsum(composite),10))
    require(composite)
    require(fsum(rough_weights) <= 1+fsum(1/i for i in range(1,c+1)))

def constants():
    s=sum(F(1,x)*F(16,15)*(F(81,80) if l else 1)*(F(25,24) if m else 1)
          for k in range(1,5) for l in range(5) for m in range(3)
          if (x:=2**k*3**l*5**m)%3!=1 and x%5!=1)
    require(s==F(4223,3600))
    r=1+s-F(1,6)-F(1,72)
    g=r+F(1,5)+F(1,7)-F(1,156)
    require(r<2 and g<F(7,3))
    print("auxiliary note constants before error term",r,g)

if __name__=='__main__':
    B=2_000_000
    f=least_factors(B)
    small(f)
    for c in [271129,271577]:
        large(c,B,f)
    constants()

def exceptions_test():
    # The toy cutoffs test logical implications. They do not exhibit the
    # asymptotic lower bound in the theorem.
    import random
    rng=random.Random(460)
    f=least_factors(250)
    nchecks=ownerchecks=0
    shapes=Counter()
    for B in (20,37,80,115,200,250):
        primes=[q for q in range(2,B+1) if f[q]==q]
        for trial in range(110):
            c=rng.randrange(1,min(16,B))
            E=set(rng.sample(primes,trial%4))
            M=prod(p for p in primes if p not in E)
            while M<=B:
                M*=next(p for p in primes if p not in E)
            n=M+c
            S=[0]
            rough=F(0,1)
            total=F(0,1)
            for a in range(1,B+1):
                if all(gcd(n-a,n-b)==1 for b in S):
                    S.append(a)
                    if c<a:
                        total+=F(1,a)
                        if all((n-a)%p for p in primes if p<=a):
                            rough+=F(1,a)
            require({p for p in primes if M%p}==E)
            require(rough<=2**len(E))
            if c in S:
                require(total<=2**len(E))
                shapes['accepted']+=1
            else:
                shapes['rejected']+=1
                m=prod(E)
                for p in primes:
                    if p<=c or p in E or c+m*p>B:
                        continue
                    owners=[a for a in S if (n-a)%p==0]
                    require(len(owners)==1 and c<owners[0]<=c+m*p and owners[0]>=p)
                    ownerchecks+=1
            nchecks+=1
    print("variable exceptional-prime profiles",nchecks,dict(shapes),"forced-owner checks",ownerchecks)
if __name__=='__main__':
    exceptions_test()
