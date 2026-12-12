#!/usr/bin/env python3
"""Independent exact gcd scans and exhaustive small partition controls."""
from math import gcd, prod, isqrt

def require(ok, msg):
    if not ok:
        raise RuntimeError(msg)

def factors(m):
    out = set()
    for p in range(2, isqrt(m)+1):
        if m % p == 0:
            out.add(p)
            while m % p == 0:
                m //= p
    if m > 1:
        out.add(m)
    return frozenset(out)

def scan(n, skip=False):
    selected = [n]
    for m in range(n-1, 0, -1):
        if skip and m == n-1:
            continue
        if all(gcd(m,b) == 1 for b in selected):
            selected.append(m)
    return selected

def late_ranks(n, selected, f):
    owner = {}
    for m in selected:
        for p in f[m]:
            require(p not in owner, ("not pairwise",n,p))
            owner[p] = m
    require(set(owner) == set().union(*f[2:]), ("incomplete",n))
    return {m: len({owner[p] for p in f[m]}) for m in range(2,n+1)
            if all(owner[p] < m for p in f[m])}

def partitions(n, k):
    f = [frozenset()] + [factors(m) for m in range(1,n+1)]
    allp = set().union(*f[2:])
    candidates = [m for m in range(2,n)
                  if not f[m] & f[n]
                  and not any(f[t] <= f[m] for t in range(m+1,n+1))]
    def go(left, chosen):
        if not left:
            seq = sorted([n,1]+chosen, reverse=True)
            ranks = late_ranks(n,seq,f)
            if ranks and min(ranks.values()) > k:
                yield seq
            return
        p = min(left)
        for m in candidates:
            if p not in f[m] or not f[m] <= left:
                continue
            if k >= 2 and any(any(f[t] <= f[m]|f[b]
                    for t in range(max(m,b)+1,n+1)) for b in chosen):
                continue
            yield from go(left-f[m],chosen+[m])
    yield from go(allp-f[n],[])

def main():
    for k, first in [(1,7),(2,31)]:
        for n in range(2,first):
            require(next(partitions(n,k),None) is None, ("earlier",k,n))
        fake = next(partitions(first,k),None)
        require(fake is not None, ("missing",k,first))
        print("minimum rank-%d fake endpoint:"%k, first, fake)
    for D in (3,5,7,11):
        primes = [p for p in range(2,D+1) if factors(p)=={p}]
        n = prod(primes)+1
        f = [frozenset()] + [factors(m) for m in range(1,n+1)]
        actual, fake = scan(n), scan(n,True)
        require(late_ranks(n,actual,f)=={}, ("actual",n))
        ranks = late_ranks(n,fake,f)
        require(set(ranks)=={n-1}, ("wrong sole violation",n,ranks))
        for p in primes:
            if p+1<=D+1 and p+1<n:
                # Since p+1 is composite for p odd, the congruence
                # argument also holds at the top boundary for D>=3.
                require(n-(p+1) in fake,("mandatory",n,p))
        require(ranks[n-1]==len(primes),("rank",n,ranks))
        require(n in fake and 1 in fake and n-1 not in fake,("boundary",n))
        print("n",n,"sole omitted coverage mark",n-1,"rank",ranks[n-1])
    print("PASS independent exact scans and minimum witnesses")

if __name__ == "__main__":
    main()
