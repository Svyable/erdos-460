from fractions import Fraction
from math import isqrt, prod
def primes(N):
    s=bytearray(b'\1')*(N+1)
    s[:2]=b'\0\0'
    for p in range(2,isqrt(N)+1):
        if s[p]: s[p*p::p]=b'\0'*((N-p*p)//p+1)
    return [p for p in range(2,N+1) if s[p]]
for Y in (5,7,11,13,17,19,23,29):
    n=prod(primes(Y)); D=isqrt(n-1)
    ps=[p for p in primes(D) if p>Y]
    groups=[]; i=0
    while i<len(ps):
        X=1<<(ps[i].bit_length()-1)
        m=1; power=2*X
        while power*(2*X)<=n//2:
            power*=2*X; m+=1
        j=i
        while j<len(ps) and ps[j]<2*X and j-i<m: j+=1
        groups.append(ps[i:j]); i=j
    if [p for g in groups for p in g]!=ps: raise AssertionError('partition')
    for g in groups:
        a=g[0]
        if not (Y<a<=D and prod(g)<=n-a and all(a<=p<2*a for p in g)):
            raise AssertionError('height or ratio')
    # Exact enclosing integer sums, avoiding huge rational denominators.
    S=10**12
    w=sum(S//g[0] for g in groups)
    h=sum(S//p for p in ps)
    print(Y,D,len(ps),len(groups),w,h)
