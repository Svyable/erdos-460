#!/usr/bin/env python3
"""Extra adversarial hunts (computed evidence only):
 (1) lift search: fix greedy residues mod p<=y, vary k in n = n0 + kQ, minimise LONG-band weight (lo > (log n)^1.5)
 (2) factorial y!+c for small y (A=n^(1/4) feasible)
 (3) alignment: in each band, fraction of small-prime survivors (p<=log n) killed by primes in (sqrtA, A] and (A, 2A]
"""
import sys, math, random, subprocess
from math import factorial
import construct as C
from analyze import load, longband

def ev(n, A, lab):
    return subprocess.run(['./rough_res', str(A), str(n), lab], capture_output=True, text=True, check=True).stdout

def case_from(out):
    cur=None
    for line in out.splitlines():
        parts=line.split()
        if not parts: continue
        d=dict(t.split('=',1) for t in parts[1:])
        if parts[0]=='SUMMARY': cur=d; cur['bands']=[]
        elif parts[0]=='BAND': cur['bands'].append(d)
    return cur

def longstats(n, lab, delta=0.5):
    A=int(n**0.25)
    c=case_from(ev(n,A,lab))
    w,p,ss,ks,nb,thr=longband(c,delta)
    return c,w,p,ss,ks,nb

def main():
    outs=[]
    print('== lift search (objective: long-band weight, delta=0.5), K lifts ==')
    print('y K base_n base_long base_ratio best_n best_k best_long best_pred best_ratio best_total')
    for y,K in ((31,3000),(37,3000),(41,2000),(43,1500),(47,600)):
        Q=C.primorial(y); ps=C.primerange(2,y+1); A=int(Q**0.25)
        g=C.greedy(A,ps); n0,_=C.crt(g); n0%=Q
        base=C.lift(n0,Q)
        c,w,p,ss,ks,nb=longstats(base,'b')
        best=None
        for k in range(1,K+1):
            n=n0+k*Q
            if n<Q: n+=Q
            cc,ww,pp,_,_,_=longstats(n,'x')
            if best is None or ww<best[1]: best=(n,ww,pp,k,float(cc['W']))
        print(y,K,base,f'{w:.4f}',f'{w/p:.3f}',best[0],best[3],f'{best[1]:.4f}',f'{best[2]:.4f}',f'{best[1]/best[2]:.3f}',f'{best[4]:.4f}')
        outs.append(ev(best[0], int(best[0]**0.25), f'liftlong_y{y}'))
    print('== factorial family ==')
    print('y c n logn W pred ratio Wlong predlong ratiolong')
    for y in (16,18,20,22,24,26,28,29):
        Y=factorial(y)
        for c in (0,1,-1,2,-2):
            n=Y+c
            if int(n**0.25)>150000000: continue
            cc,w,p,ss,ks,nb=longstats(n,'f')
            outs.append(ev(n,int(n**0.25),f'fact{c:+d}_y{y}'))
            print(y,c,n,f"{float(cc['logn']):.2f}",cc['W'],cc['pred'],cc['ratio'],f'{w:.4f}',f'{p:.4f}',f'{w/p:.3f}')
    open('extra_raw.txt','w').write('\n'.join(outs))
main()
