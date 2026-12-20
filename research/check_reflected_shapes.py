from itertools import product
from math import prod,isqrt,factorial
def primes(n):return [p for p in range(2,n+1) if all(p%k for k in range(2,isqrt(p)+1))]
def test(D):
 ps=primes(2*D)
 B=[p for p in ps if p>D]
 T=prod(ps)
 seen=set()
 count=0
 for rows in product(*[[None]+[(p,i) for p in B if p>q for i in (0,1)] for q in B]):
  n=0
  for q,row in zip(B,rows):
   if row is None: d=1 if q==3 else (2 if q%3==1 else 4)
   else:
    p,i=row
    d=p-q if i==0 else 2*q-p
   n+=d*(T//q)*pow(T//q,-1,q)
  n%=T
  x=n+T,2*T-n
  assert all(all((v%p==0)==(p<=D) for p in ps) for v in x)
  edges={(q,p,i) for q in ps for p in B if q<=p for i in (0,1) if (x[i]-p)%q==0}
  assert edges=={(q,*row) for q,row in zip(B,rows) if row}
  seen.add(frozenset((p,i) for q,p,i in edges))
  count+=1
 for pattern in seen:
  assert all(sum(p<=r for p,i in pattern)<=j for j,r in enumerate(B))
 assert len(seen)==factorial(2*len(B)-1)//(factorial(len(B))*factorial(len(B)-1))
 assert count==prod(range(1,2*len(B),2))
 assert sum(len(pat)==len(B)-1 and len(set(p for p,i in pat))==len(pat) for pat in seen)==2**(len(B)-1)
 return count,len(seen)
for D in (2,3,4,5,9,10,13,17,19,23,29,31):
 print(D,test(D))
