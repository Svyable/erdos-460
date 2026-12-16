#!/usr/bin/env python3
"""Structured families beyond plain CRT residue choice (computed evidence only).
For sizes matched to primorials Q=y#: evaluate truncated rough weight a<=n^(1/4) and a<=n^(1/3).
Families: y#, y#+1, y#-1, k*y# (k=2,3,6), k*y#+1, k*y#-1, lcm(1..y)+c, y!+c (c small), m^2 near Q,
near-squares, highly composite (superfactorial-like products), primorials of primorials, random controls.
"""
import sys, math, random, subprocess
from math import lcm, factorial, isqrt

def primerange(a,b):
    s=bytearray([1])*(b+1); out=[]
    for i in range(2,b+1):
        if s[i]:
            if i>=a: out.append(i)
            s[i*i::i]=bytearray(len(s[i*i::i]))
    return out
def primorial(y):
    P=1
    for p in primerange(2,y+1): P*=p
    return P
def lcm_upto(y):
    L=1
    for k in range(1,y+1): L=lcm(L,k)
    return L

def evaluate(n, A, label):
    return subprocess.run(['./rough_res', str(A), str(n), label], capture_output=True, text=True, check=True).stdout
def summ(out):
    return dict(t.split('=') for t in out.splitlines()[0].split()[1:])

def families(y, rng):
    Q = primorial(y)
    F = {}
    F['primorial'] = Q
    F['primorial+1'] = Q+1
    F['primorial-1'] = Q-1
    for k in (2,3,6):
        F[f'{k}P'] = k*Q; F[f'{k}P+1'] = k*Q+1; F[f'{k}P-1'] = k*Q-1
    L = lcm_upto(y)
    for c in (0,1,-1,2):
        F[f'lcm{c:+d}'] = L + c
    Y = factorial(y)
    for c in (0,1,-1):
        F[f'fact{c:+d}'] = Y + c
    # squares near Q: m^2 with m ~ sqrt(Q) but m chosen so that m has small prime factors? plain nearest square
    m = isqrt(Q); F['square_near'] = m*m
    F['square_near+1'] = m*m+1
    # square of primorial
    F['primorial_sq'] = Q*Q
    # highly composite: product of first primes with decreasing exponents (superior highly composite style)
    hc = 1; e = 6
    for p in primerange(2, 200):
        if e < 1: break
        hc *= p**e; e = int(e*0.7)
    # scale to near Q by multiplying by primorial ratio
    F['highly_composite'] = hc
    for s in range(3):
        F[f'random{s}'] = rng.randrange(Q//2, 2*Q)
    return F

def main():
    ys = [int(x) for x in sys.argv[1:]]
    rng = random.Random(7)
    outs = []
    print('y family n logn W_quarter pred_q ratio_q W_third pred_t ratio_t')
    for y in ys:
        for lab, n in families(y, rng).items():
            if n < 16: continue
            res = []
            for e, tag in ((0.25,'q'), (1/3,'t')):
                A = int(n ** e)
                if A > 150000000:
                    res.append({'logn': str(math.log(n)), 'W': 'nan', 'pred': 'nan', 'ratio': 'nan'}); continue
                out = evaluate(n, A, f'{lab}_{tag}_y{y}')
                outs.append(out)
                res.append(summ(out))
            q, t = res
            print(y, lab, n, f"{float(q['logn']):.2f}", q['W'], q['pred'], q['ratio'], t['W'], t['pred'], t['ratio'])
    with open('structured_raw_' + '_'.join(map(str, ys)) + '.txt', 'w') as f:
        f.write('\n'.join(outs))
main()
