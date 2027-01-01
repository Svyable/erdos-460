"""Finite independent GCD scan. No Lean output used."""
from math import gcd
from functools import lru_cache
from collections import Counter
def primes(n):
 return [p for p in range(2,n) if all(p%q for q in range(2,p))]
def test(n):
 S=[]
 for d in range(n):
  if all(gcd(n-d,n-a)==1 for a in S):S.append(d)
 F=[d for d in range(1,n) if all(gcd(n-d,n-a)==1 for a in range(d))]
 assert set(F)<=set(S)
 ps=primes(n)
 owner={p:next((a for a in S if (n-a)%p==0),n) for p in ps}
 counts=Counter()
 for c in set((0,n//2,n)):
  for step in (2,4,7,12,19):
   cuts=list(range(0,n,step))
   if cuts[-1]!=n-1:cuts.append(n-1)
   bands=list(zip(cuts,cuts[1:]))
   T=[]
   for l,r in bands:
    T.append([d for d in range(l+1,r+1) if all(gcd(n-d,n-a)==1 for a in range(l+1) if d>c or a in S)])
   clock={p:(x if x<=c else n%p) for p,x in owner.items()}
   used={}; raw=Counter(); peak=Counter(); dense=0; bad=0; lost=0; pruned=0
   for i,(l,r) in enumerate(bands):
    future=[e for t in T[i+1:] for e in t]
    local=Counter(); dirty=False
    for d in T[i]:
     good=d in (S if d<=c else F)
     w=10000//d
     lost+=0 if good else w
     dirty |= not good
     witness=False
     for p in ps:
      if p>d or (n-d)%p:continue
      options=[a for a in range(l+1,d) if (n-a)%p==0 and (d>c or a in T[i])]
      if not options:continue
      raw[p]+=w
      if d<=c and not any(all(gcd(n-a,n-e)==1 for e in future) for a in options):
       pruned+=1
       continue
      local[p]+=w
      if l<clock[p]<=r:
       assert used.setdefault(p,i)==i
       witness=True
     assert good or witness
    bad+=dirty
    peak |= local
   assert lost<=sum(peak.values())<=sum(raw.values())
   assert bad<=len(set(clock[p] for p in used))
   counts['systems']+=1
   counts['pruned']+=pruned
   counts['improved']+=sum(peak.values())<sum(raw.values())
   counts['loss']+=lost
   counts['joint']+=sum(peak.values())
   counts['raw']+=sum(raw.values())
 return counts
if __name__=='__main__':
 result=sum((test(n) for n in range(2,151)),Counter())
 print(dict(result))
 assert result['improved']>0

def wheel_scan():
    from fractions import Fraction
    from collections import defaultdict
    rows = tight = doubles = 0
    for n in range(2,501):
        slots = defaultdict(list)
        for d in range(1,n):
            if gcd(n-d,6)!=1:
                continue
            for p in range(5,min(n-d,d)+1):
                if (n-d)%p or d>=7*p:
                    continue
                slots[p].append(d)
        for p,ds in slots.items():
            rows += 1
            assert len(ds)<=2
            doubles += len(ds)==2
            value = sum(Fraction(1,d) for d in ds)
            limit = Fraction(4,3*p)
            assert value<=limit
            tight += value==limit
    assert tight and doubles
    print('wheel rows, double hits, equality', rows, doubles, tight)

if __name__=='__main__':
    wheel_scan()
