from math import gcd, isqrt, prod
def prime(p):
    return p>=2 and all(p%d for d in range(2,isqrt(p)+1))
def nextprime(x):
    while not prime(x): x+=1
    return x
def crt(n,m,r,p):
    return n+m*((r-n)*pow(m,-1,p)%p),m*p
def run(Y):
    P=prod(p for p in range(2,Y+1) if prime(p))
    q=nextprime(Y+1)
    p=nextprime(max(P,q)+1)
    r=2*p%P
    a=r+(q-2)*p
    d=a+P*p
    n,m=crt(0,P,r,p)
    for s in range(Y+1,d+1):
        if s!=p and prime(s) and (s<=a or d%s==0):
            residue=next(t for t in range(s) if (s>a or t!=a%s) and (a%s!=0 or t!=0) and (d%s!=0 or t!=0))
            n,m=crt(n,m,residue,s)
    n+=m*(d*d//m+1)
    owners=[n]
    for b in range(1,a+1):
        if all(gcd(n-b,v)==1 for v in owners):
            owners.append(n-b)
    if n-a not in owners or any(v%p==0 for v in owners if v!=n-a):
        raise AssertionError("delay failed")
    if not (Y<a<d and d*d<n and gcd(n,d)==1 and gcd(n-a,n-d)%p==0):
        raise AssertionError("witness failed")
    print(Y,P,q,p,r,a,d,n.bit_length(),len(owners),a/p)
if __name__=="__main__":
    for Y in (3,5,7): run(Y)
