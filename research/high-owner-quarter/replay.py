from fractions import Fraction
from math import gcd, prod, isqrt

def primes(m):
    return [p for p in range(2,m+1) if all(p%d for d in range(2,isqrt(p)+1))]

def crt(rows):
    n,m=0,1
    for p,r in rows:
        n += m*((r-n)*pow(m,-1,p)%p)
        m *= p
    return n,m

def scan(n,M):
    owners=[0]
    rejected={}
    for a in range(1,M+1):
        hits=[b for b in owners if gcd(n-a,n-b)>1]
        if hits: rejected[a]=hits
        else: owners.append(a)
    return owners,rejected

def need(ok,msg):
    if not ok: raise AssertionError(msg)

for b in (3,5,7):
    P=prod(primes(b-1))
    ps=[p for p in primes(3000) if p>b and (p+b)%P==0 and (p+1)%b==0][:4]
    need(len(ps)==4,'prime controls')
    targets=[b+2*p for p in ps]
    M=max(targets)
    qlist=primes(M)
    n,m=crt((q,0 if q<b else -1 if q==b else b) for q in qlist)
    n+=m*(1+M**3//m)
    owners,rejected=scan(n,M)
    need(n%P==0 and n%b!=0 and b in owners,'selected high owner')
    for a,p in zip(targets,ps):
        need(a**3<n and b>2 and a>3*b and a<4*p,'strict bounds')
        need([q for q in qlist if q<=a and (n-a)%q==0]==[p],'unique witness')
        need(rejected[a]==[b],'actual greedy owner')
    w=b*sum((Fraction(1,a) for a in targets),Fraction())
    need(w>Fraction(b,3)*sum((Fraction(1,p) for p in ps),Fraction()),'reciprocal charge')
    print('CRT b=',b,'targets=',targets,'normalized load=',w)
n=prod(primes(19))
owners,rejected=scan(n,149)
need(31 in owners and all(31 in rejected[a] for a in (89,149)),'known actual owner')
for a,p in ((89,29),(149,59)):
    need(a**3<n and a<4*p and (n-a)%p==0,'primorial strict control')
    need(all((n-a)%q for q in primes(a//4)),'quarter rough')
need(12==4*3 and (21-12)%3==0,'equality boundary is not quarter rough')
print('19-primorial owner-reuse and strict boundary pass')
