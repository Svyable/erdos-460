#!/usr/bin/env python3
"""Adversarial constructions of n minimising truncated rough weight (computed evidence only).
usage: construct.py y0 y1
For each primorial level y (y0..y1): Q = primorial(y); target size ~ Q (n in [Q, 2Q) so A=n^(1/4) comparable).
Constructions:
  primorial      n = Q
  greedy         residues mod p<=y chosen prime by prime (ascending), each p picks residue killing most
                 surviving weight of a in [p, A]; n = CRT solution lifted into [Q, 2Q)
  greedy_desc    same but primes descending
  rand_repair    random residues mod p<=y, then greedy repair sweeps; best of several seeds; lifted to [Q,2Q)
  rand_n         control: n = Q + random offset < Q (free residues mod all primes)
After fixing p<=y, the lift n = n0 + kQ leaves freedom k; we also do 'lift_search': scan k in [1,K] and
take the k minimising W over a<=A (uses large-prime residues). Report both.
"""
import sys, math, random, subprocess, json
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
import numpy as np

def evaluate(n, A, label):
    out = subprocess.run(['./rough_res', str(A), str(n), label], capture_output=True, text=True, check=True).stdout
    return out

def parse_summary(out):
    d = {}
    for tok in out.splitlines()[0].split()[1:]:
        k, v = tok.split('='); d[k] = v
    return d

def crt(residues):
    # residues: dict p->r ; returns n0 mod Q
    n0, Q = 0, 1
    for p, r in residues.items():
        # solve n = n0 mod Q, n = r mod p
        t = ((r - n0) * pow(Q, -1, p)) % p
        n0 += Q * t; Q *= p
    return n0, Q

def lift(n0, Q):
    if n0 >= Q: n0 %= Q
    return n0 if n0 >= Q else n0 + Q  # in [Q, 2Q)

def survivors_mask(A, residues):
    alive = np.ones(A+1, dtype=bool); alive[0] = False
    for p, r in residues.items():
        a0 = r % p
        start = a0 if a0 >= p else a0 + p
        if start == 0: start = p
        alive[start::p] = False
    return alive

def best_residue(A, p, alive, w):
    # weight of surviving a in [p,A] with a = r mod p, per r
    idx = np.nonzero(alive[p:])[0] + p
    if len(idx) == 0: return 0
    sums = np.bincount(idx % p, weights=w[idx], minlength=p)
    return int(np.argmax(sums))

def greedy(A, ps, descending=False):
    alive = np.ones(A+1, dtype=bool); alive[0] = False
    w = 1.0/np.arange(A+1, dtype=float).clip(1)
    res = {}
    order = sorted(ps, reverse=descending)
    for p in order:
        r = best_residue(A, p, alive, w)
        res[p] = r
        a0 = r % p
        start = a0 if a0 >= p else a0 + p
        alive[start::p] = False
    return res

def weight(A, alive):
    idx = np.nonzero(alive)[0]
    return float(np.sum(1.0/idx))

def rand_repair(A, ps, rng, sweeps=3):
    res = {p: rng.randrange(p) for p in ps}
    w = 1.0/np.arange(A+1, dtype=float).clip(1)
    for s in range(sweeps):
        improved = False
        for p in ps:
            others = {q: r for q, r in res.items() if q != p}
            alive = survivors_mask(A, others)
            r = best_residue(A, p, alive, w)
            if r != res[p]:
                res[p] = r; improved = True
        if not improved: break
    return res

def lift_search(n0, Q, A, K):
    best = None
    for k in range(1, K+1):
        n = n0 + k*Q
        A2 = int(n ** 0.25)
        d = parse_summary(evaluate(n, A2, 'x'))
        W = float(d['W'])
        if best is None or W < best[1]: best = (n, W, k, A2)
    return best

def main():
    y0, y1 = int(sys.argv[1]), int(sys.argv[2])
    K = int(sys.argv[3]) if len(sys.argv) > 3 else 0
    ys = [y for y in primerange(y0, y1+1)]
    rng = random.Random(460)
    allout = []
    rows = []
    for y in ys:
        Q = int(primorial(y))
        ps = list(primerange(2, y+1))
        n_ref = Q
        A = int(n_ref ** 0.25)
        if A < 4: continue
        cases = {}
        cases['primorial'] = Q
        g = greedy(A, ps); n0, _ = crt(g); cases['greedy'] = lift(n0, Q)
        gd = greedy(A, ps, True); n0d, _ = crt(gd); cases['greedy_desc'] = lift(n0d, Q)
        best = None
        for s in range(4):
            rr = rand_repair(A, ps, rng)
            n0r, _ = crt(rr); n = lift(n0r, Q)
            A2 = int(n ** 0.25)
            W = float(parse_summary(evaluate(n, A2, 'x'))['W'])
            if best is None or W < best[0]: best = (W, n)
        cases['rand_repair'] = best[1]
        for s in range(3):
            cases[f'rand_n{s}'] = Q + rng.randrange(1, Q)
        for lab, n in cases.items():
            A2 = int(n ** 0.25)
            out = evaluate(n, A2, f'{lab}_y{y}')
            allout.append(out)
            d = parse_summary(out)
            rows.append((y, lab, n, d))
        if K:
            for lab, n0 in (('greedy', n0), ('greedy_desc', n0d)):
                bn, bW, bk, bA = lift_search(n0 % Q, Q, A, K)
                out = evaluate(bn, bA, f'{lab}_liftbest_y{y}')
                allout.append(out)
    with open(f'adv_raw_{y0}_{y1}.txt', 'w') as f:
        f.write('\n'.join(allout))
    print('y label n A W pred ratio Wsmall llln')
    for y, lab, n, d in rows:
        print(y, lab, n, d['A'], d['W'], d['pred'], d['ratio'], d['Wsmall'], d['llln'])

if __name__ == '__main__':
    main()
