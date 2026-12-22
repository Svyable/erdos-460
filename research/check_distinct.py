"""Independent sieve, collision reconstruction and exact weights."""
from fractions import Fraction
from math import isqrt

def require(ok):
    if not ok:
        raise ValueError("expiry audit failed")

def least(x):
    for d in range(2, isqrt(x)+1):
        if x%d == 0:
            return d
    return x

def audit():
    N = 200000
    p = list(range(N))
    for d in range(2,isqrt(N)+1):
        if p[d]==d:
            for m in range(d*d,N,d):
                if p[m]==m:
                    p[m]=d
    count = hits = clashes = 0
    for n in range(3,N):
        seen = {}
        loss = Fraction()
        for a in range(1,isqrt(isqrt(n))+1):
            m = n-a
            if p[m] <= a**4:
                continue
            hits += 1
            t = m+p[m]
            require(n<t<2*n and t%p[m]==0 and p[m]>a)
            if t in seen:
                b = seen[t]
                h = t-n
                q = p[n-b]
                require(p[m]==h+a and q==h+b and a**3<=h<N)
                k,r = divmod(t,p[m]*q)
                require(r==0 and 1<=k<=2*N//(h*(h+1)))
                clashes += 1
                loss += Fraction(1,a)
            else:
                seen[t]=a
        if loss:
            count += 1
    n=17297523
    require([least(n-a) for a in [2,4]]==[1697,1699])
    require(n-2+1697==n-4+1699==17299218)
    require(clashes>0 and count>0)
    print(N-3,"endpoints,",hits,"hits,",clashes,"repeated times,",count,"affected endpoints")
if __name__=="__main__":
    audit()
