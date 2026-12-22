"""Exact independent check of the adaptive charges, including the anchor."""
from fractions import Fraction as F
from math import gcd

N=300
H=[F(0)]
P=[[] for _ in range(N+1)]
for i in range(1,N+1):
    H.append(H[-1]+F(1,i))
    if i>=2 and not P[i]:
        for j in range(i,N+1,i):
            P[j].append(i)
def check(n):
    A=[n]
    R=set()
    for x in range(n-1,0,-1):
        if all(gcd(x,m)==1 for m in A):
            A.append(x)
        if all(q>n-x for q in P[x]):
            R.add(x)
    for M,B,S in [(A,F(1),set(A[1:])),(range(1,n+1),1+H[n],R)]:
        paid=set()
        left=set(range(1,n))
        for m in M:
            for q in P[m]:
                cost=H[m//q]*len(P[m])*(n-m+1)*B
                if cost<=q:
                    paid.update(range(q,m,q))
                else:
                    left.difference_update(range(q,m,q))
        weight=lambda T:sum((F(1,n-x) for x in T),F(0))
        assert S<=left and left-S<=paid
        assert B*weight(paid)<=sum(F(1,n-m+1) for m in M)
        assert weight(left)<=1+(2 if M is A else 1)*weight(S)
for n in range(1,N+1):
    check(n)
# Negative control. Omitting the return sum undercharges the sole mark 2^k.
m=128
assert len(P[m])==1 and 2>=len(P[m])
assert sum(F(1,m-x) for x in range(2,m,2))>1
print("height charge passed through",N,"and harmonic deletion rejected")
