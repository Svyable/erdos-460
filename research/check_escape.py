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
