"""Exact finite controls for VanishingForest. No floating point logs."""
from fractions import Fraction
from math import gcd, isqrt

def require(b):
    if not b:
        raise ValueError("forest control failed")

def prime(x):
    return x > 1 and all(x % q for q in range(2, isqrt(x)+1))

def check(n, roots, edges):
    H = (n-1).bit_length()
    L = H.bit_length()-1
    require(L > 0 and 2**L <= H and n <= 2**H)
    require(all(gcd(n-d,n-e) == 1 for d in roots for e in roots if d != e))
    ages = set(roots)
    for parent, d, p in edges:
        require(parent == 0 or parent in ages)
        require(parent < d < n and d not in ages)
        require(prime(p) and (n-parent)%p == (n-d)%p == 0)
        require(p >= H*(H+1)*max(1,parent))
        ages.add(d)
    loss = sum(Fraction(1,d) for d in ages-roots)
    bill = sum(Fraction(1,d*(L+d.bit_length()-1)) for d in ages)
    require(loss <= Fraction(1,L) + bill)
    return len(ages-roots)

p, q = 4099, 16777259
n = 1 + p + p*q
require(check(n, {1}, [(1,1+p,p), (1+p,1+p+2*q,q)]) == 2)
require(check(4099*100, set(), [(0,i*4099,4099) for i in range(1,100)]) == 99)
require(check(4099*100+2, {2}, [(2,2+i*4099,4099) for i in range(1,100)]) == 99)
# Removing pairwise coprimality breaks the sieve exception injection.
require(gcd(30,18) > 1 and min(p for p in range(2,31) if 30%p == 0) ==
        min(p for p in range(2,19) if 18%p == 0))
# Removing the size test breaks even the pre-absorption bound.
H = 16
L = 4
mass = sum(Fraction(1,d) for d in range(2, 1025, 2))
require(mass > Fraction(1,L) + mass/L)
print("200 linked marks and two negative controls passed")
