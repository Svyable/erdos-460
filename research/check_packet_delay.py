"""Exact real anchored greedy CRT delay, no factoring enormous translates."""
from math import gcd,isqrt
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
 hits=sum(sum(a%p==3 for a in range(1,B+1)) for p in P)
 print(B,'digits',len(str(n)), 'selected',s,'delayed hits',hits)
