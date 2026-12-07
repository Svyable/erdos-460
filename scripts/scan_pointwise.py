#!/usr/bin/env python3
"""Exact fixed-point enclosures for the minimum of the forced rough sum.
Requires numpy and numba. No random sampling, no floating comparisons.
For each integer n in each complete dyadic interval, lower and upper
bounds are obtained by partitioning distances [a,b] and using
P^-(m)>b (lower) or P^-(m)>a (upper).  Integer weights are rounded
outward with denominator SCALE.  The full greedy sums are evaluated
at selected rough-minimum candidates, not minimized over all n.
"""
import argparse, csv, sys, math
import numpy as np
from numba import njit
SCALE=1<<40

@njit
def sums_at(n, spf, include_zero):
    used=np.zeros(n+1,np.uint8)
    if include_zero:
        t=n
        while t>1:
            p=spf[t]; used[p]=1
            while t%p==0: t//=p
    rl=ru=gl=gu=0
    for d in range(1,n):
        m=n-d
        if m==1 or spf[m]>d:
            rl+=SCALE//d; ru+=(SCALE+d-1)//d
        t=m; ok=True
        while t>1:
            p=spf[t]
            if used[p]:
                ok=False; break
            while t%p==0: t//=p
        if not ok: continue
        gl+=SCALE//d; gu+=(SCALE+d-1)//d
        t=m
        while t>1:
            p=spf[t]; used[p]=1
            while t%p==0: t//=p
    return rl,ru,gl,gu

def scan(N,div):
    assert 2<=N<=(1<<22)-1
    spf=np.arange(N+1,dtype=np.int32)
    for p in range(2,math.isqrt(N)+1):
        if spf[p]==p:
            sl=spf[p*p::p]; np.minimum(sl,p,out=sl)
    spf[1]=N+1 # 1 is rough for every positive cutoff in the scan
    lo=np.zeros(N+1,dtype=np.int64); hi=np.zeros_like(lo)
    cs=np.empty(N+2,dtype=np.int32); cs[0]=0
    a=1
    while a<N:
        b=min(N-1,a+a//div)
        ns=np.arange(a+1,N+1,dtype=np.int32)
        l=np.maximum(1,ns-b); r=ns-a
        for cutoff,weight,out in ((b,SCALE//b,lo),(a,(SCALE+a-1)//a,hi)):
            np.cumsum(spf>cutoff,dtype=np.int32,out=cs[1:])
            count=(cs[r+1]-cs[l]).astype(np.int64)
            out[a+1:]+=count*weight
        a=b+1
    # Independent gcd scan for small n; validate exact fixed-point kernels.
    for n in range(2,min(101,N+1)):
        for b in (False,True):
            selected=[n] if b else []
            g=0; gup=0
            for d in range(1,n):
                m=n-d
                if all(math.gcd(m,t)==1 for t in selected):
                    selected.append(m); g+=SCALE//d; gup+=(SCALE+d-1)//d
            rl,ru,gl,gu=sums_at(n,spf,b)
            assert (gl,gu)==(g,gup)
            assert lo[n]<=rl<=ru<=hi[n]
    writer=csv.writer(sys.stdout)
    writer.writerow(['start','end','lower_min_n','lower_min_units','candidate_n','rough_exact_lower_units','rough_exact_upper_units','full_nozero_lower_units','full_nozero_upper_units','full_zero_lower_units','full_zero_upper_units','scale'])
    for k in range(8,N.bit_length()):
        left,right=2**k,2**(k+1)-1
        if right>N: break
        i=left+int(np.argmin(lo[left:right+1]))
        j=left+int(np.argmin(hi[left:right+1]))
        # Refine the two enclosure minimizers; choose the smaller upper bound.
        rows=[]
        for n in sorted({i,j}):
            rl,ru,gl,gu=sums_at(n,spf,False)
            rl2,ru2,gl2,gu2=sums_at(n,spf,True)
            assert (rl,ru)==(rl2,ru2) and lo[n]<=rl<=ru<=hi[n]
            rows.append((ru,n,rl,gl,gu,gl2,gu2))
        ru,n,rl,gl,gu,gl2,gu2=min(rows)
        writer.writerow([left,right,i,int(lo[i]),n,rl,ru,gl,gu,gl2,gu2,SCALE])

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--max-n',type=int,default=(1<<22)-1);ap.add_argument('--ratio-divisor',type=int,default=16)
    args=ap.parse_args(); assert args.ratio_divisor>=1
    scan(args.max_n,args.ratio_divisor)
