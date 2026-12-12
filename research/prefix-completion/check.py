from fractions import Fraction
from math import gcd, factorial, isqrt

def require(h, why):
    if not h:
        raise AssertionError(why)

def sieve(n):
    flags = bytearray(b'\1') * (n+1)
    flags[:2] = b'\0\0'
    for p in range(2, isqrt(n)+1):
        if flags[p]:
            flags[p*p:n+1:p] = b'\0' * ((n-p*p)//p+1)
    return flags

def greedy(n, D):
    S = []
    for d in range(min(n,D+1)):
        if all(gcd(n-d,n-a)==1 for a in S):
            S.append(d)
    return S

def completion(n,D,S,P):
    A = set(S)
    for d in range(D+1,n):
        p = n-d
        if p==1 or P[p] and all((n-a)%p for a in S):
            A.add(d)
    return A

def weight(A):
    return sum((Fraction(1,d) for d in A if d), Fraction(0))

checks=0
for n in range(2,121):
    P=sieve(n)
    actual=greedy(n,n-1)
    E=weight({n-p for p in range(2,n) if P[p]}|{n-1})
    for D in range(n):
        S=[d for d in actual if d<=D]
        A=completion(n,D,S,P)
        require({a for a in A if a<=D}==set(S), ('prefix',n,D))
        require(all(gcd(n-a,n-b)==1 for a in A for b in A if a<b),
                ('pairwise',n,D))
        require(all(any(gcd(n-d,n-a)>1 for a in A) for d in range(n) if d not in A),
                ('maximal',n,D))
        require(weight(A)<=weight(S)+E, ('cost',n,D))
        checks+=1
print('finite exact prefix-completion cases:', checks)

def is_prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))

def next_prime(n):
    p=n+1
    while not is_prime(p):
        p+=1
    return p

previous=0
for q in (3,5,7):
    r=next_prime(q)
    W=factorial(q-1)
    M=W*q*r*r
    # n=W*t, t=1/W mod q, then t advanced by q to meet the r^2 condition.
    t=pow(W,-1,q)
    t+=q*((q-W*t)*pow(W*q,-1,r*r)%(r*r))
    n=W*t
    while n<=max(previous,q+r*r):
        n+=M
    P=sieve(n)
    scale=10**9
    # Certified upper rational enclosure, rather than a floating sum.
    upper=sum((scale+n-p-1)//(n-p) for p in range(2,n) if P[p])
    require(upper<=16*scale, ('envelope',q,n))
    require(n%W==0 and n%q==1 and n%(r*r)==q, ('CRT',q,n))
    require(greedy(n,q-1)==[0,1], ('wheel',q,n))
    require(greedy(n,q)==[0,1,q], ('chronology',q,n))
    require((n-q)%(r*r)==0 and not P[n-q], ('composite',q,n))
    A=completion(n,q-1,[0,1],P)
    require(q not in A, ('disagreement',q,n))
    cap=sum((scale+d-1)//d for d in A if d)
    require(cap<=18*scale, ('completed weight',q,n))
    # Coverage/pairwise of the large witness via an independent marking sieve.
    owner=[False]*(n+1)
    for a in (0,1):
        m=n-a
        z=m
        for p in range(2,isqrt(z)+1):
            if z%p==0:
                require(not owner[p],('duplicate prefix factor',n,p))
                owner[p]=True
                while z%p==0:
                    z//=p
        if z>1:
            require(not owner[z],('duplicate prefix factor',n,z))
            owner[z]=True
    for a in A-{0,1,n-1}:
        p=n-a
        require(P[p] and not owner[p],('duplicate prime',n,p))
        owner[p]=True
    covered=bytearray(n+1)
    for p in range(2,n+1):
        if owner[p]:
            covered[p:n+1:p]=b'\1'*((n-p)//p+1)
    require(all(covered[n-d] for d in range(n) if d not in A),
            ('large coverage',n))
    print(dict(q=q,r=r,D=q-1,n=n,E_upper=str(Fraction(upper,scale)),
               completion_upper=str(Fraction(cap,scale)),omitted_composite=n-q))
    previous=n
