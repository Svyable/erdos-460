"""Direct greedy scan versus the six-return accounting. No primality oracle."""
from fractions import Fraction as F
from math import gcd
primes=[p for p in range(2,1601) if all(p%i for i in range(2,p))]
# Distinguish a seventh return. A uniform unit cap fails already in one fiber.
def check(n):
    s=n%2
    D=n-s-1
    A=[n]
    for m in range(n-1,0,-1):
        if all(gcd(m,b)==1 for b in A):
            A.append(m)
    src={p for p in primes if 5<=p<=D and (n-s)%p}
    blockers={}
    R=set()
    for p in src:
        x=n-s-p
        if x in A:
            continue
        pairs=[(b,q) for b in A if b>x and gcd(b,x)>1
               for q in primes if q<=x and x%q==0 and b%q==0]
        assert pairs
        for b,q in pairs:
            assert q in src|{3} and q<p and (b-x)%(2*q)==0
            if b-x<=12*q:
                blockers.setdefault(q,set()).add(p)
        if not any(b-x<=12*q for b,q in pairs):
            assert all(b-x>=14*q for b,q in pairs)
            R.add(p)
    for q,rows in blockers.items():
        assert sum(F(q,s+p) for p in rows) <= (F(39,40) if q>3 else 2)
    return len(R),max(map(len,blockers.values()),default=0)
obs=[check(n) for n in range(5,801)]
assert max(a for a,b in obs)>0
print("endpoints",len(obs),"distant probes",sum(a for a,b in obs))
q,n=5297,90052
rows=[3+2*j*q for j in (1,2,4,5,7)]
assert n%2==0 and (n-3)%q==0
assert all(gcd(n-3,n-b)==1 for b in (0,1))
assert all(all(p%i for i in range(2,p)) for p in [q]+rows)
assert all(p<n and n%p and (n-p)%q==0 for p in rows)
assert sum(F(q,p) for p in rows)>1
print("Seventh-return unit cap fails",n,q,rows)

# Check the arbitrary-return construction independently of the Lean sieve.
for J in (1,2,3,6,12,24,50):
    L,D=2*(J+1),500
    for t in (p for p in primes if L<p<=D):
        if t>L+40:
            break
        b=t%L
        x,mod=0,1
        for q in primes:
            if q>D:break
            a=b if q>L else (0 if q==2 else b+1+((b+1-t)%q==0))
            x+=mod*((a-x)*pow(mod,-1,q)%q)
            mod*=q
        n=x+mod
        assert n%2==0 and 0<b<L
        assert all((n-b)%q for q in primes if q<=b)
        assert n%t
        for q in primes:
            if q<=t and (n-t)%q==0:
                assert q>L and (n-b)%q==0 and t-b>J*q
print('Arbitrary-return wheel controls passed')
