"""Independent integer scans and exact rational controls. No floating point."""
from fractions import Fraction as F
from math import gcd
from functools import lru_cache

def check(b,*info):
    if not b:
        raise ArithmeticError(info)

@lru_cache(None)
def lpf(m):
    for i in range(2,m+1):
        if m%i==0:
            return i
    return 10**9 # unit, above every offset tested

def weight(ds):
    return sum((F(1,d) for d in ds),F())

@lru_cache(None)
def scan(n):
    product=n
    greedy=set()
    rough=set()
    for d in range(1,n):
        if lpf(n-d)>d:
            rough.add(d)
        if gcd(product,n-d)==1:
            greedy.add(d)
            product*=n-d
    check(rough<=greedy,n)
    return greedy,rough,weight(greedy),weight(rough)

def main():
    pairs=counts=labels=0
    for n in range(1,121):
        _,_,W,R=scan(n)
        for b in (1,4,13):
            costs,extra,early=[],[],[]
            for h in range(b,b+20):
                G,T,S,_=scan(n+h)
                c=weight(d for d in G if d<=h or d not in T)
                tail=weight(d for d in T if d>h)
                check(S==c+tail and tail<=R<=W,n,h)
                p=weight(d for d in T if 2<=d<=b)
                check(p<=c<=S<=W+c,n,h)
                costs.append(S)
                extra.append(c)
                early.append(p)
                pairs+=1
            for t in (F(1,3),F(1),F(3,2),F(2),F(5,2)):
                def low(xs,u):
                    return sum(x<=u for x in xs)
                check(low(costs,t)<=low(extra,t)<=low(costs,W+t),n,b,t)
                check(low(extra,t)<=low(early,t),n,b,t)
                counts+=1
    for M,Y in [(30,5),(210,7),(420,7),(2310,11)]:
        for s in range(1,Y//2+1):
            L,R,_,_=scan(M-s)
            G,T,_,_=scan(M+s)
            check(not any(2<d<=Y for d in scan(M)[0]|scan(M+1)[0]),M)
            for p in range(s+1,Y-s+1):
                if lpf(p)!=p:
                    continue
                check(p-s in R and p-s in L,M,p,s)
                if s>=2:
                    check(p+s in G-T and not any(s+2<=d<=Y for d in T),M,p,s)
                labels+=1
    # A cheap prefix need not transfer. Both tests use actual anchors.
    check(3 in scan(29)[0] or 2 in scan(29)[0],29)
    check(5 in scan(32)[0]-scan(32)[1] and 5 not in scan(31)[0],32)
    # Transport of the full aligned tail fails for greedy choices at 31->32.
    delta=weight(d for d in scan(32)[0] if d>=5)-weight(d for d in scan(31)[0] if d>=4)
    check(delta>F(3,10),delta)
    print('PASS pairs',pairs,'thresholds',counts,'prime labels',labels,
          'full aligned greedy tail increase at 31->32:',delta)
if __name__=='__main__':
    main()
