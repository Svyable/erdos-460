"""Check the finite deletion step on genuine scans, independently of Lean."""
from math import gcd
from fractions import Fraction as F
N=500
pf=[{} for _ in range(N+1)]
for q in range(2,N+1):
    if not pf[q]:
        for m in range(q,N+1,q):
            t=m
            while t%q==0:
                t//=q
            pf[m][q]=m//t
double=None
checks=0
for n in range(6,N+1):
    A=[]
    owner={q:n for q in pf[n]}
    for m in range(n-1,0,-1):
        if all(q not in owner for q in pf[m]):
            A.append(m)
            for q in pf[m]:
                owner[q]=m
    s=n%2
    D=n//3
    L=n.bit_length()-1
    col={}
    for p in range(1,D+1):
        for q,t in pf[n-s-p].items():
            if q>s+p or t>D:
                col.setdefault(q,[]).append(p)
                assert len(col[q])<=2
                if len(col[q])==2 and double is None:
                    double=(n,s,D,q,col[q][:])
    for S in ([n],[n-1],A[:2],A[-2:]):
        M=[m for m in A if any(gcd(m,x)>1 for x in S)]
        assert len(M)<=len(S)*L
        Q=set().union(*(pf[m] for m in M))
        assert len(Q)<=len(S)*L*L
        Y=max(1,len(S)*L*L)
        removed={p for q in Q for p in col.get(q,[]) if p>Y}
        assert sum(F(1,s+p) for p in removed)<=2
        checks+=1
assert double
print("sets",checks,"first failure of a one-hit cap",double)

# Independent brute force for the two-sided cut. Use all rejected rows.
from itertools import combinations
def subsets(xs):
    for k in range(len(xs)+1):
        for a in combinations(xs,k):
            yield frozenset(a)
cuts=0
for n in range(6,22):
    A=[]
    for m in range(n-1,0,-1):
        if all(gcd(m,x)==1 for x in [n]+A):
            A.append(m)
    P={n-m:{x for x in A if gcd(x,m)>1} for m in range(1,n) if m not in A}
    def inside(T):
        return {d for d,v in P.items() if v<=T}
    def mass(U):
        return sum(F(1,d) for d in U)
    def weight(T):
        return mass(n-x for x in T)
    for b in (F(1,8),1,2,5):
        T=max(subsets(A),key=lambda t:mass(inside(t))-b*weight(t))
        U=inside(T)
        assert mass(P)<=mass(U)+b*weight(A)
        for V in subsets(T):
            assert b*weight(V)<=mass(d for d in U if P[d]&V)
            cuts+=1
print("reverse cuts",cuts)
