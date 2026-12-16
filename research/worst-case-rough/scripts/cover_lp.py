#!/usr/bin/env python3
"""Adversary's dual: covering program for the small-prime part (computed evidence only).
Choose one residue r_p per prime p<=y to minimise the surviving rough weight over a<=X,
where a survives the small primes iff a ≢ r_p (mod p) for every prime p<=min(a,y).
Solve exactly (MILP, HiGHS) and the LP relaxation; report dual weights of the LP
(dual of coverage constraints: value of 'a' to the adversary's covering) and which a
cannot be covered at all (a with no prime p<=min(a,y)... a=1 always survives).
usage: cover_lp.py
"""
import math, sys, subprocess
sys.stdout.reconfigure(line_buffering=True)
import numpy as np
from scipy.optimize import milp, linprog, LinearConstraint, Bounds
from scipy.sparse import lil_matrix, csr_matrix
from construct import primerange, primorial, crt, lift

def build(y, X):
    ps = primerange(2, y+1)
    # variables: x_{p,r} then s_a (a=1..X)
    xidx = {}; nx = 0
    for p in ps:
        for r in range(p):
            xidx[(p, r)] = nx; nx += 1
    sidx = {a: nx + a - 1 for a in range(1, X+1)}
    nv = nx + X
    return ps, xidx, sidx, nv, nx

TL = 420
def solve(y, X, integer=True):
    ps, xidx, sidx, nv, nx = build(y, X)
    c = np.zeros(nv)
    for a in range(1, X+1): c[sidx[a]] = 1.0/a
    # coverage constraints: s_a + sum_{p<=min(a,y)} x_{p, a mod p} >= 1
    rows = []
    A = lil_matrix((X + len(ps), nv))
    lb = []; ub = []
    for a in range(1, X+1):
        A[a-1, sidx[a]] = 1
        for p in ps:
            if p <= a:
                A[a-1, xidx[(p, a % p)]] += 1
        lb.append(1); ub.append(np.inf)
    for i, p in enumerate(ps):
        for r in range(p):
            A[X+i, xidx[(p, r)]] = 1
        lb.append(1); ub.append(1)
    A = csr_matrix(A)
    if integer:
        integ = np.zeros(nv); integ[:nx] = 1
        res = milp(c, constraints=LinearConstraint(A, lb, ub), integrality=integ, bounds=Bounds(0, 1), options={'time_limit': TL})
        if res.x is None: return None, None, None
        x = res.x
        residues = {}
        for (p, r), j in xidx.items():
            if x[j] > 0.5: residues[p] = r
        return res.fun, residues, (res.status, getattr(res,'mip_gap',None), getattr(res,'mip_dual_bound',None))
    else:
        res = linprog(c, A_ub=-A[:X], b_ub=-np.ones(X), A_eq=A[X:], b_eq=np.ones(len(ps)), bounds=(0, 1), method='highs')
        # duals: linprog marginals for A_ub
        dual_cov = -res.ineqlin.marginals  # convert to >= form
        return res.fun, None, dual_cov

def surviving_small(y, X, residues):
    surv = []
    for a in range(1, X+1):
        if all(a % p != residues[p] % p for p in residues if p <= a):
            surv.append(a)
    return surv

def main():
    print('y X=n^(1/4)-ish  MILP_opt LP_opt primorial_smallsurv greedy_smallsurv  (small-prime survivors weight only)')
    out = []
    for y in [int(v) for v in sys.argv[1:]] or [11, 13, 17, 19, 23, 29, 31, 37, 41, 43]:
        Q = primorial(y)
        X = int(Q ** 0.25)
        if X < 3: continue
        opt, res, st = solve(y, X, True)
        if opt is None:
            print(y, X, 'MILP no solution within time limit', flush=True); continue
        if True:
            pass
        lp, _, dual = solve(y, X, False)
        # primorial residues r_p=0
        prim = {p: 0 for p in primerange(2, y+1)}
        wp = sum(1/a for a in surviving_small(y, X, prim))
        # dual summary: a with positive dual
        pos = [(a, dual[a-1]) for a in range(1, X+1) if dual[a-1] > 1e-9]
        # n from residues, lifted into [Q,2Q)
        n0, _ = crt(res); n = lift(n0 % Q, Q)
        out.append((y, X, opt, lp, wp, n, res, pos))
        print(y, X, f'{opt:.5f}', f'{lp:.5f}', f'{wp:.5f}', 'milp_status', st, n, 'residues', [res[p] for p in sorted(res)])
        # dual: total dual mass and top dual a's
        top = sorted(pos, key=lambda t: -t[1])[:12]
        print('    dual: #a with positive dual', len(pos), 'sum dual', f'{sum(d for _, d in pos):.4f}', 'top', [(a, round(d, 4)) for a, d in top])
        # which surviving a at optimum
        sv = surviving_small(y, X, res)
        print('    small-prime survivors at MILP optimum:', sv[:60], 'count', len(sv))
    with open('cover_lp_results.txt', 'w') as f:
        for y, X, opt, lp, wp, n, res, pos in out:
            f.write(f'{y} {X} {opt:.6f} {lp:.6f} {wp:.6f} {n} {res}\n')
            f.write('  dual ' + ' '.join(f'{a}:{d:.5f}' for a, d in pos) + '\n')
main()
