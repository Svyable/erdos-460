#!/usr/bin/env python3
"""Independent construction and gcd oracle, with no dependence on Lean proof code."""
from math import gcd,isqrt

def require(ok,label):
    if not ok: raise ValueError(label)

def prime(n):
    if n<2:return False
    return all(n%p for p in range(2,isqrt(n)+1))

def factors(n):
    out=[]
    for p in range(2,isqrt(n)+1):
        if n%p==0:
            out.append(p)
            while n%p==0:n//=p
        if p*p>n:break
    if n>1:out.append(n)
    return out

def build(t,k):
    c=t+1
    v=t+1
    while not prime(v) or v%5!=2:v+=1
    a=v+1
    Q=[]; q=a+1
    while len(Q)<k:
        if prime(q) and all(p>c for p in factors(v+2*q)):Q.append(q)
        q+=1
    B=[a+2*q for q in Q]; top=max(B)
    E={5,t,v,*Q,*[p for q in Q for p in factors(v+2*q)]}
    primes=[p for p in range(2,top+1) if prime(p)]
    n,M=0,1
    for p in primes:
        r=1
        if p==5:r=3
        elif p in Q:r=a
        elif p in E:
            bad={x%p for x in [1,c,a,*B]}
            r=next(r for r in range(p) if r not in bad)
        n+=M*((r-n)*pow(M,-1,p)%p);M*=p
    if n<=top:n+=M
    return n,c,a,Q,B,primes

def replay(n,top,primes):
    marks=[];own={}
    for a in range(top+1):
        # gcd(n-a,n-b)=gcd(n-a,a-b) reduces exact huge integer tests.
        if all(gcd(n-a,a-b)==1 for b in marks):
            marks.append(a)
            for p in primes:
                if (n-a)%p==0 and p not in own:own[p]=a
    return marks,own

def check(t,k):
    n,c,a,Q,B,ps=build(t,k)
    marks,own=replay(n,max(B),ps)
    require(own[5]==c,'five owner')
    earlier=[p for p in ps if (n-a)%p==0 and p in own and own[p]<a]
    require(earlier==[5],'sole earlier blocking prime')
    for q,b in zip(Q,B):
        require(own[q]==b and b==a+2*q and q>a,'target owner')
        require(a not in marks and a+q not in marks,'both preceding hits rejected')
        require(3*c*q>c*b,'strict amplification exceeds c/15')
    print(f't={t} k={k} endpoint_digits={len(str(n))} min_reversal={min(c*q/(5*b) for q,b in zip(Q,B)):.6f}')
    return len(Q)

def main():
    t_values=[7,17,37,67,97,127,157,197,257,307,457,577,677,857,997]
    count=sum(check(t,1) for t in t_values)
    count+=sum(check(t,k) for t,k in [(17,5),(97,10),(197,20),(457,20)])
    n=50;ps=[p for p in range(2,n) if prime(p)]
    _,own=replay(n,39,ps)
    require(own[11]==39 and own[3]==11,'small counterexample')
    require([p for p in ps if (n-17)%p==0 and p in own and own[p]<17]==[3],'unique blocker')
    require(own[3]*11>own[11]*3,'normalized descent fails')
    print('PASS',count,'simultaneous target owners plus n=50')
if __name__=='__main__':main()
