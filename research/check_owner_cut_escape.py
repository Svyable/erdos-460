#!/usr/bin/env python3
"""Independent exact gcd replay of the owner-cut escape theorem."""
from math import gcd, lcm, prod
from fractions import Fraction
from functools import lru_cache

def need(ok, message):
    if not ok:
        raise AssertionError(message)

@lru_cache(maxsize=None)
def factors(m):
    out=[]
    p=2
    while p*p<=m:
        if m%p==0:
            out.append(p)
            while m%p==0:
                m//=p
        p+=1
    if m>1:
        out.append(m)
    return tuple(out)

def trace(n):
    selected=[]
    tau={}
    for d in range(n):
        by_gcd=all(gcd(n-d,n-c)==1 for c in selected)
        by_labels=not any(r in tau for r in factors(n-d))
        need(by_gcd==by_labels, ("independent scans",n,d))
        if by_gcd:
            selected.append(d)
            for r in factors(n-d):
                need(r not in tau, ("unique owner",n,d,r))
                tau[r]=d
    return selected,tau

def cut_mask(n,tau,C,H,D):
    return all(D%r==0 for r,c in tau.items()
        if c<H and r<=H-c and (c==0 or c in C))

def check_family(n,p,b,D,t,C,tau):
    H=b-D
    need(0<D and D%p==0 and t*D<b, ("height",n,p,b,D,t))
    need(cut_mask(n,tau,C,H,D),("mask",n,p,b,D,t,C))
    need(all(D%r==0 for r in range(2,t+1) if factors(r)==(r,)),
         ("small labels",n,p,D,t))
    witnesses=[]
    for j in range(1,t+1):
        d=b-j*D
        labels=[r for r in factors(n-d) if tau[r]<d]
        need(labels,("rejected shadow",n,p,b,D,j))
        for r in labels:
            c=tau[r]
            need(0<c<d and c not in C and D%r and r>t and r<=d-c,
                 ("cut escape",n,p,b,D,j,r,c))
        witnesses.append(labels[0])
    need(len(set(witnesses))==len(witnesses),
         ("distinct labels",n,p,b,D,t))
    # Written owner-capacity consequence, verified as exact rational arithmetic.
    outside={tau[r] for r in witnesses}
    K=0
    power=1
    while power*(t+1)<n:
        power*=t+1
        K+=1
    for c in outside:
        labels=[r for r in witnesses if tau[r]==c]
        need((n-c)%prod(labels)==0 and len(labels)<=K,
             ("owner product capacity",n,p,b,D,t,c))
    if K:
        need(Fraction(t,K*H)<=sum((Fraction(1,c) for c in outside),Fraction()),
             ("outside reciprocal capacity",n,p,b,D,t))
    return witnesses

def main():
    counts=dict(endpoints=0,families=0,multi=0,meaningful_cut=0,rows=0)
    for n in range(2,701):
        S,tau=trace(n)
        counts["endpoints"]+=1
        for p,b in tau.items():
            if not b:
                continue
            L=1
            for t in range(1,5):
                L=lcm(L,t)
                D=lcm(p,L)
                H=b-D
                if t*D>=b:
                    continue
                if not cut_mask(n,tau,set(),H,D):
                    continue
                C={c for c in S if 0<c<H and
                    all(D%r==0 for r in factors(n-c) if r<=H-c)}
                relevant=any(any(r<=H-c for r in factors(n-c)) for c in C)
                check_family(n,p,b,D,t,C,tau)
                counts["families"]+=1
                counts["multi"]+=int(t>1)
                counts["meaningful_cut"]+=int(relevant)
                counts["rows"]+=t
    # Nonempty cut, two positive escape labels, one shared outside owner.
    S,tau=trace(107)
    need(tau[19]==88 and tau[2]==1 and tau[3]==tau[5]==2,"positive source")
    qs=check_family(107,19,88,38,2,{1},tau)
    need(qs==[3,5] and {tau[r] for r in qs}=={2},"distinct owners falsifier")
    # The large factor 53 of the cut mark 106 need not divide the stride.
    need(106%53==0 and 38%53!=0 and 53>50-1,"gap cutoff improvement")
    need(not cut_mask(107,tau,{1,2},50,38),"cut-enlargement perturbation")
    # Omitting the anchor mask permits only a zero owner.
    S,tau=trace(8)
    need(tau[3]==5 and tau[2]==0 and (8-(5-3))%2==0,
         "anchor omission witness")
    need(not cut_mask(8,tau,set(),2,3),"anchor mask is necessary")
    # A zero stride gives the selected source, not an earlier rejected row.
    S,tau=trace(3)
    need(tau[2]==1 and 1 in S and 1-1*0==1,"positive stride boundary")
    need(counts["meaningful_cut"]>0 and counts["multi"]>0,"nonvacuity")
    print("PASS",counts)
    print("FALSIFIER distinct owners: n=107, p=19, b=88, D=38, t=2, C={1}; labels 3,5 both owned at 2")

if __name__=="__main__":
    main()
