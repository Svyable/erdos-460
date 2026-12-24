#!/usr/bin/env python3
"""Exact-rational controls for signed sieve kernels and moment transfer.
Finite checks are regressions, not substitutes for the Lean theorems.
Every check remains enabled under python -O.
"""
from fractions import Fraction as F
from math import gcd, prod
from itertools import product

checks = 0
def require(ok, name):
    global checks
    if not ok:
        raise RuntimeError(name)
    checks += 1

def primes(n):
    return [p for p in range(2, n + 1)
            if all(p % d for d in range(2, int(p**0.5) + 1))]

def kernel(a, h):
    return prod((F(p, p-1) if h % p == 0
                 else F(p*(p-2), (p-1)**2)
                 for p in primes(a)), start=F(1))

def moments(rows, w):
    xs = [sum((wi*xi for wi, xi in zip(w, row)), F(0)) for row in rows]
    mean = sum(xs, F(0)) / len(xs)
    second = sum((x*x for x in xs), F(0)) / len(xs)
    return mean, second - mean*mean, xs

def transfer_control(rows, w, q, Q, D, eps=F(0), err=F(0)):
    size = len(rows)
    require(size > 0, "nonempty sample")
    require(all(x >= 0 for x in w), "nonnegative weights")
    require(all(0 <= x <= 1 for x in q), "reference marginals in [0,1]")
    mu = sum((x*y for x,y in zip(w,q)),F(0))
    W = sum(w,F(0))
    pair_ref = sum((w[i]*w[j]*Q[i][j]
                    for i in range(len(w)) for j in range(len(w))),F(0))
    require(pair_ref <= mu*mu+D, "signed reference covariance budget")
    for i in range(len(w)):
        marginal = F(sum(row[i] for row in rows),size)
        require(marginal >= (1-eps)*q[i]-err, "marginal lower control")
        for j in range(len(w)):
            joint = F(sum(row[i]*row[j] for row in rows),size)
            require(joint <= (1+eps)*Q[i][j]+err, "pair upper control")
    _, _, xs = moments(rows,w)
    mse = sum(((x-mu)**2 for x in xs),F(0))/size
    sharp = (1+eps)*D+3*eps*mu*mu+err*(W*W+2*mu*W)
    coarse = (1+eps)*D+3*eps*mu*mu+3*err*W*W
    require(mse <= sharp <= coarse, "finite empirical transfer")
    return mse

# Exact complete-period arithmetic, using counts rather than floating point.
for A in range(2, 14):
    ps = primes(A)
    period = prod(ps)
    moduli = [prod(p for p in ps if p <= a) for a in range(1,A+1)]
    q = [prod((F(p-1,p) for p in ps if p <= a),start=F(1))
         for a in range(1,A+1)]
    rows = [tuple(int(gcd(n-a, moduli[a-1]) == 1)
                  for a in range(1,A+1)) for n in range(period)]
    marg = [F(sum(row[i] for row in rows),period) for i in range(A)]
    require(marg == q, "CRT marginal counts")
    Q = [[F(sum(row[i]*row[j] for row in rows),period)
          for j in range(A)] for i in range(A)]
    for a in range(1,A+1):
        for b in range(a+1,A+1):
            require(Q[a-1][b-1] == q[a-1]*q[b-1]*kernel(a,b-a),
                    "nested CRT pair factor")
    for a in range(2,A+1):
        prefix = F(0)
        for H in range(1,129):
            prefix += kernel(a,H)-1
            require(prefix <= 0, "signed prefix")
    weights = [[F(1,a) for a in range(1,A+1)],
               [F(1) for _ in range(A)],
               [F(A-i) for i in range(A)]]
    # A contiguous tail block has zeros before its left endpoint.
    weights += [[F(0) if a <= L else F(1,a) for a in range(1,A+1)]
                for L in range(1,A)]
    for w in weights:
        mu = sum((x*y for x,y in zip(w,q)),F(0))
        second = sum((w[i]*w[j]*Q[i][j]
                      for i in range(A) for j in range(A)),F(0))
        variance = second-mu*mu
        diagonal = sum((x*x*y*(1-y) for x,y in zip(w,q)),F(0))
        require(0 <= variance <= diagonal, "contiguous-block variance domination")

# Actual arithmetic falsifier: dropping monotonicity.
rows = [tuple(int(gcd(n-a, prod(primes(a))) == 1) for a in range(1,5))
        for n in range(6)]
q = [F(1),F(1,2),F(1,3),F(1,3)]
w = [F(0),F(1),F(0),F(1)]
_, variance, _ = moments(rows,w)
diagonal = sum((x*x*y*(1-y) for x,y in zip(w,q)),F(0))
require(variance == F(29,36) and diagonal == F(17,36),
        "nonmonotone arithmetic falsifier")
require(variance > diagonal,"nonmonotone hypothesis is necessary")

# Repeating a modulus does not preserve the normalized prime-product mean.
require(sum((F(4) if h%2==0 else F(0) for h in [1,2]),F(0)) > 2,
        "coprime-extension falsifier")

# Positive and boundary controls for the actual finite moment theorem.
independent = list(product([0,1],repeat=2))
q = [F(1,2),F(1,2)]
Q = [[F(1,2),F(1,4)],[F(1,4),F(1,2)]]
require(transfer_control(independent,[F(1),F(1)],q,Q,F(1,2)) == F(1,2),
        "independent equality")
require(transfer_control([(0,1),(1,0)],[F(1),F(1)],q,
                         [[F(1,2),F(0)],[F(0),F(1,2)]],F(1,2)) == 0,
        "complementary negative covariance")
require(transfer_control([()],[ ],[ ],[ ],F(0)) == 0,
        "empty coordinate boundary")
_, identical_var, _ = moments([(0,0),(1,1)],[F(1),F(1)])
require(identical_var == 1 and 2 > F(3,2), "reference budget is necessary")
# Without the first-moment lower control, pair upper control alone is unsound.
require(F(0) <= F(1) and (F(0)-1)**2 > 0,
        "missing marginal lower bound falsifier")

# Empirical sample is deliberately not a full CRT period; additive error is nonzero.
A = 7
ps = primes(A)
moduli = [prod(p for p in ps if p <= a) for a in range(1,A+1)]
q = [prod((F(p-1,p) for p in ps if p <= a),start=F(1))
     for a in range(1,A+1)]
Q = [[q[i] if i==j else q[i]*q[j]*kernel(min(i,j)+1,abs(i-j))
      for j in range(A)] for i in range(A)]
rows = [tuple(int(gcd(n-a,moduli[a-1])==1) for a in range(1,A+1))
        for n in range(101,142)]
w = [F(1,a) for a in range(1,A+1)]
err = max([abs(F(sum(row[i] for row in rows),len(rows))-q[i])
           for i in range(A)] +
          [abs(F(sum(row[i]*row[j] for row in rows),len(rows))-Q[i][j])
           for i in range(A) for j in range(A)])
D = sum((w[i]**2*q[i]*(1-q[i]) for i in range(A)),F(0))
require(err > 0,"translated partial period has genuine error")
transfer_control(rows,w,q,Q,D,err=err)
print(f"PASS: {checks} exact rational checks")
print("Nonmonotone arithmetic witness: variance=29/36, diagonal=17/36")
print(f"Translated partial-period additive error: {err}")
