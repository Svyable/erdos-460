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
