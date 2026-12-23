"""Exact real anchored greedy CRT delay, no factoring enormous translates."""
from math import gcd,isqrt
from fractions import Fraction
def primes(B):
 return [p for p in range(2,B+1) if all(p%d for d in range(2,isqrt(p)+1))]
def require(condition):
 if not condition: raise RuntimeError("packet regression failed")
P=[5,29,109]
require(all(p%8==5 for p in P))
require(all(pow(q,(p-1)//2,p)==1 for p in P for q in P if p!=q))
for B in [10,30,50,110,300,1000,2000]:
 Q=sorted(set(primes(B))|set(P))
 n,M=0,1
 for q in Q:
  r=3 if q in P else 1
  n+=M*((r-n)*pow(M,-1,q)%q); M*=q
 n+=M*(B//M+1)
 require(n>B)
 s=[0]
 for a in range(1,B+1):
  if all(gcd(n-a,n-b)==1 for b in s):s.append(a)
 require(1 in s and all((n-a)%p for a in s for p in P))
 def smooth(m):
  for p in P:
   while m%p==0:
    m//=p
  return m==1
 expected=[0,1]+[a for a in range(2,B+1) if smooth(a-1)]
 require(s==expected)
 require(all((n-a)%q for a in s if a>1 for q in primes(B)))
 w=sum(Fraction(1,a) for a in s if a>0)
 w2=1+sum(Fraction(1,m+1) for m in range(1,B) if smooth(m))
 prod=Fraction(1)
 for p in P:prod*=Fraction(p,p-1)
 require(w==w2 and w<=Fraction(1,2)+prod)
 excluded=1
 for q in primes(B):
  if q not in P:excluded*=q
 require((n-1)%excluded==0)
 hits=sum(sum(a%p==3 for a in range(1,B+1)) for p in P)
 print(B,'digits',len(str(n)), 'selected',s,'delayed hits',hits)
