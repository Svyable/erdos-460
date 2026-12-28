"""Finite exact controls for the single-parent proof."""
from fractions import Fraction
from math import isqrt


def require(b):
    if not b:
        raise AssertionError("sifted row failure")


def prime(p):
    return p >= 2 and all(p % q for q in range(2, isqrt(p)+1))


hits = surviving = 0
for n in range(2, 801):
    H = (n-1).bit_length()
    for t in range(max(1, n-4), n+1):
        for p in range(2, t//2+1):
            if t%p or not prime(p):
                continue
            seen = set()
            charge = Fraction(0)
            for m in range(p,t,p):
                d = n-m
                J = (d//p-1).bit_length()
                if 2*max(1,n-t)*H*(J+1) > (p.bit_length()-1)*p:
                    continue
                hits += 1
                require(H <= d*d)
                if any(m%q == 0 for q in (2,3,5)):
                    continue
                surviving += 1
                k = t//p-m//p
                require(k not in seen and k*p <= d and k <= 2**J)
                seen.add(k)
                require(all((m//p)%q for q in (2,3,5)))
                charge += Fraction(1,d)
            require(2*max(1,n-t)*H*charge <= p.bit_length()-1)
require(0 < surviving < hits)
# Omitting divisibility by the label breaks quotient injectivity.
require(21//7 == 22//7 and 21 != 22)
# The product bound is essential for summing label costs.
require(5*7 > 2**4 and 5 <= 2**4 and 7 <= 2**4)
print(hits, "local incidences,", surviving, "sifted incidences, controls passed")

# At n=35 the age-one root 34 links 17 with J=0. With K=1,
# the upper strip boundary is exact at height 17.
def in_strip(n, t, p, m, H, A, K):
    require(0 < m < t < n <= 2**H and prime(p) and m%p == t%p == 0)
    j = ((n-m)//p-1).bit_length()
    cost = 2*(n-t)*H
    bits = (p.bit_length()-1)*p
    return A < n-t and cost*(j+1) <= bits < cost*(K+1)

require([in_strip(35,34,17,17,h,0,1) for h in (16,17,18)] == [False,False,True])
require(not in_strip(35,34,17,17,18,1,1))
require(in_strip(35,34,17,17,34,0,1) and not in_strip(35,34,17,17,35,0,1))
# At equality inflating J from zero to one succeeds. One height later it fails.
require(2*17*2 == 17*4 < 2*18*2)
print("strict strip, height inflation and prefix controls passed")

# The multiplier-two example is one unit beyond the allowed slack.
p, m, t, n, H = 101, 101, 303, 305, 9
require(n <= 2**H and prime(p) and m%p == t%p == 0)
require(2*(n-t)*H*2 <= p*(p.bit_length()-1) and (n-m)//p == 2)
require(t%2 == 1 and n-t == 2 and n-m == 2*p+2)
require(not (n-t <= 1 or t%2 == 0))
# All finite first-generation witnesses at and below the stated bound.
checked = 0
for p in range(3, 100):
    if not prime(p):
        continue
    for m in range(p, 401, p):
        q = next(i for i in range(2, m+1) if m%i == 0)
        for A in range(6):
            for d in range(5+A, 2*q+A+1):
                for gap in range(p, d, p):
                    require(d-gap <= A or (m+gap)%2 == 0)
                    checked += 1
require(checked > 1000)
print("linear cutoff incidences", checked, "and one-unit mutation passed")

# Transpose the incidence relation. Each endpoint may choose any edge.
from collections import defaultdict
bands = defaultdict(dict)
for m in range(2, 501):
    for p in range(2,m+1):
        if m%p or not prime(p):
            continue
        for k in range(1,20):
            t = m+k*p
            for b in range(p+1):
                n = t+b
                H = (n-1).bit_length()
                J = ((n-m)//p-1).bit_length()
                if 2*max(1,b)*H*(J+1) <= p*(p.bit_length()-1):
                    bands[m,k.bit_length()-1][n] = Fraction(1,n-m)
require(len(bands) > 100)
for (m,j),row in bands.items():
    require(sum(row.values()) <= Fraction(2,j+1))
# Dropping the endpoint budget permits a whole progression of residuals.
require(sum(Fraction(1, 3+b) for b in range(100)) > 2)
print("transposed prime budgets passed",len(bands),"bands")
