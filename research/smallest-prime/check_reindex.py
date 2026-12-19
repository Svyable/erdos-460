# Exact cross-check of the smallest-prime reindexing of the Erdos 460(iii) rough sum.
from fractions import Fraction
N=3000
spf=list(range(N+1))
for i in range(2,int(N**.5)+1):
    if spf[i]==i:
        for j in range(i*i,N+1,i):
            if spf[j]==j: spf[j]=i
isprime=lambda x: x>1 and spf[x]==x
def direct(n):
    s=Fraction(0)
    for a in range(1,n):
        m=n-a
        # rough: no prime p<=a divides m  <=> m==1 or spf(m)>a
        if m==1 or spf[m]>a: s+=Fraction(1,a)
    return s
def owners(n):
    s=Fraction(1,n-1) if n>1 else Fraction(0)
    for p in range(2,n):
        if not isprime(p) or n%p==0: continue
        k=n//p
        if k==1 or spf[k]>=p: s+=Fraction(1,n%p)
    return s
bad=[n for n in range(2,N+1) if direct(n)!=owners(n)]
print("checked n=2..%d, mismatches:"%N, bad[:10])
