"""Independent exact arithmetic controls for CrossScale.lean."""
from math import isqrt, prod
from itertools import pairwise


def primes(h):
    return [p for p in range(2, h+1) if all(p % j for j in range(2, isqrt(p)+1))]


def check(d):
    p = next(a for a in primes(2*d) if a>d)
    h = p*p
    ps = primes(h)
    w = prod(ps)
    successor = dict(pairwise(primes(2*h)))
    z = sum(successor[q]*(w//q)*pow(w//q,-1,q) for q in ps if q>d)
    n = h+1+(z-h-1)%w
    assert h < n <= h+w <= h+4**h
    assert all((n % q == 0) == (q <= d) for q in ps)
    assert all((n-successor[q])%q==0 for q in ps if q>d)
    good = [a for a in range(1,h) if all((n-a)%q for q in ps if q<=a)]
    assert good == [1,p], (d,good)
    chain = [q for q in ps if q>d]
    for b in (1,2,4,8):
        if 2*b>=n:
            continue
        sources = [q for q,r in pairwise(chain) if r-q <=2*b]
        assert prod(n-2*i for i in range(1,b+1))%prod(sources)==0
        assert p**max(0,len(chain)-1-(chain[-1]-p)//(2*b+2)) <= n**b
    return h-1


if __name__ == "__main__":
    print(sum(map(check, range(2,45))), "offsets checked across 43 cutoffs")
