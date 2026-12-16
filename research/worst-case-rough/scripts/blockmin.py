#!/usr/bin/env python3
"""Per-dyadic-block minima of truncated rough weights W4, W3 from scan csv, with baseline prediction and fits."""
import sys, math
import numpy as np
fn = sys.argv[1]
data = np.loadtxt(fn, delimiter=',', skiprows=1)
n = data[:,0].astype(np.int64); W4 = data[:,2]; W3 = data[:,4]
# baseline prediction
maxA = int(data[:,3].max())+2
sieve = np.ones(maxA+1, dtype=bool); primes=[]
for i in range(2, maxA+1):
    if sieve[i]:
        primes.append(i); sieve[i*i::i] = False
V = np.ones(maxA+1); v = 1.0; pi = 0
for a in range(1, maxA+1):
    while pi < len(primes) and primes[pi] <= a: v *= 1-1/primes[pi]; pi += 1
    V[a] = v
cumpred = np.cumsum(V[1:]/np.arange(1, maxA+1))
def pred(A): return cumpred[A-1]
print('block_lo block_hi minW4 argmin4 pred4 ratio4 minW3 argmin3 pred3 ratio3 medianW4 medianW3 loglog_hi')
rows=[]
k=1
while 2**k <= n[-1]:
    lo, hi = 2**k, min(2**(k+1)-1, n[-1])
    m = (n>=lo)&(n<=hi)
    if m.sum()==0: break
    i4 = np.argmin(np.where(m, W4, np.inf)); i3 = np.argmin(np.where(m, W3, np.inf))
    p4 = pred(int(data[i4,1])); p3 = pred(int(data[i3,3]))
    # median
    rows.append((lo,hi,W4[i4],n[i4],p4,W3[i3],n[i3],p3,np.median(W4[m]),np.median(W3[m])))
    print(lo, hi, f'{W4[i4]:.4f}', n[i4], f'{p4:.4f}', f'{W4[i4]/p4:.3f}', f'{W3[i3]:.4f}', n[i3], f'{p3:.4f}', f'{W3[i3]/p3:.3f}', f'{np.median(W4[m]):.4f}', f'{np.median(W3[m]):.4f}', f'{math.log(math.log(hi)):.3f}')
    k+=1
# fits of block minima vs log log and log log log
xs = np.array([math.log(math.log(r[1])) for r in rows if r[1] >= 2**10])
for idx, name in ((2,'minW4'),(5,'minW3')):
    ys = np.array([r[idx] for r in rows if r[1] >= 2**10])
    A1 = np.vstack([xs, np.ones_like(xs)]).T
    c1 = np.linalg.lstsq(A1, ys, rcond=None)[0]
    xl = np.log(xs)
    A2 = np.vstack([xl, np.ones_like(xl)]).T
    c2 = np.linalg.lstsq(A2, ys, rcond=None)[0]
    r1 = ys - A1@c1; r2 = ys - A2@c2
    print(f'{name}: fit a*loglog + b: a={c1[0]:.4f} b={c1[1]:.4f} rms={np.sqrt(np.mean(r1**2)):.4f}; fit a*logloglog + b: a={c2[0]:.4f} b={c2[1]:.4f} rms={np.sqrt(np.mean(r2**2)):.4f}')
