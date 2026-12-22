"""Independent exact controls; no asserts that disappear under -O."""
from fractions import Fraction as Q
from math import gcd, prod

def require(v, witness):
    if not v:
        raise RuntimeError(witness)

def primes(n):
    sieve = bytearray(b'\1')*(n+1)
    sieve[:2] = b'\0\0'
    for p in range(2,int(n**.5)+1):
        if sieve[p]:
            sieve[p*p:n+1:p]=b'\0'*((n-p*p)//p+1)
    return [p for p in range(2,n+1) if sieve[p]]

cases=0
for J in range(7,85):
    for r in range(3):
        v=sum(Q(17,J+17*j) for j in range(1,J+1) if j%3!=r)
        require(v<=Q(39,20),(J,r,v))
        cases+=1
require(sum(Q(18,100+18*j) for j in range(1,101) if j%3)>Q(39,20),"19 negative control")
pmax=2400
ps=primes(pmax)
spf=list(range(pmax+1))
for p in ps:
    for k in range(p,pmax+1,p):
        if spf[k]==k: spf[k]=p
def factors(m):
    while m>1:
        p=spf[m]
        yield p
        while m%p==0:m//=p
removed=old=survivors=fibers=0
for n in range(30,pmax+1):
    owner={p:0 for p in factors(n)}
    buckets={}
    s=n%2
    P={p for p in ps if 5<=p<n-s and (n-s)%p}
    for a in range(1,n):
        F=list(factors(n-a))
        blocks=[(q,owner[q]) for q in F if q in owner]
        if not blocks:
            for q in F: owner[q]=a
            continue
        if a-s not in P: continue
        for q,b in blocks:
            require(q%2 and (a-b)%(2*q)==0,(n,a,q,b))
            j=(a-b)//(2*q)
            if j<=6 or a<=18*b:
                buckets[q]=buckets.get(q,Q(0))+Q(1,a)
        if all((a-b)>12*q for q,b in blocks):
            old+=1
            if any(a<=18*b for q,b in blocks): removed+=1
            else: survivors+=1
    for q,v in buckets.items():
        require(v<=Q(39,40*q)+(1 if q==3 else 0),(n,q,v))
        fibers+=1
print(cases,"exact small seam cases;",fibers,"fiber checks;",old,"old distant,",removed,"newly paid,",survivors,"survive")
# Wheel counting inequality on a bounded sampled arithmetic family.
pset=set(primes(200000))
wheelcases=0
R=[3,5,7,11]
W=prod(R)
for q in [3,5,7,11,13,17,19]:
    for b in range(100,501,11):
        for s in [0,1]:
            allowed=[j for j in range(W) if all((b+2*q*j-s)%r for r in R if r!=q)]
            delta=Q(prod(r-1 for r in R if r!=q),prod(r for r in R if r!=q))
            require(len(allowed)==delta*W,(q,b,s,len(allowed)))
            for T in [2,5,18]:
                J=(T-1)*b//(2*q)
                actual=sum(Q(q,b+2*q*j) for j in range(1,J+1) if b+2*q*j-s in pset)
                require(actual<=delta*Q(T-1,2)+Q(W*q,b),(q,b,s,T,actual))
                wheelcases+=1
print(wheelcases,"wheel controls")
