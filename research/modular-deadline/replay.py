"""Strict anchored scan, independent arithmetic checks; no analytic claim."""
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from math import gcd


def need(ok, *ctx):
    if not ok:
        raise AssertionError(ctx)


@lru_cache(None)
def factors(m):
    out, p = [], 2
    while p*p <= m:
        if m % p == 0:
            out.append(p)
            while m % p == 0:
                m //= p
        p += 1
    if m > 1:
        out.append(m)
    return tuple(out)


def scan(n):
    by_gcd, by_factors, own = [], [], {}
    for a in range(n):
        if all(gcd(n-a, n-b) == 1 for b in by_gcd):
            by_gcd.append(a)
        fp = factors(n-a)
        if all(p not in own for p in fp):
            by_factors.append(a)
            own.update((p, a) for p in fp)
    need(by_gcd == by_factors, n, by_gcd, by_factors)
    return by_gcd, own


def rho(n, M):
    return 1+(n-1)%M


def deadlines(n):
    D = {}
    for a in range(1, n):
        fp = factors(n-a)
        small = [p for p in fp if p <= a]
        for p in fp if not small else small if len(small) == 1 else ():
            if n % p:
                D.setdefault(p, a)
    return D


def replay(n):
    B, own = scan(n)
    D = deadlines(n)
    shadows = defaultdict(dict)
    false = {}
    for b in B[1:]:
        m = n-b
        used = {p for c in B if c < b for p in factors(n-c)}
        need(not used.intersection(factors(m)), n, b)
        need(all(used.intersection(factors(x)) for x in range(m+1, n+1)), n, b)
        for d in range(2, m+1):
            if m % d:
                continue
            for a in range(b-d, 0, -d):
                W = [p for p in factors(n-a) if own[p] < a]
                need(W and all((n-a)//d % p == 0 and m % p for p in W), n, b, d, a, W)
                q = (n-a)//d
                if factors(q) == (q,):
                    need(own[q] < a and q <= a, n, b, d, a, q)
                    false.setdefault('unqualified', (n,b,d,a,q))
                    if own[q] > 0:
                        shadows[own[q]].setdefault(q, (b,d,a))
                if factors(d) == (d,) and min(W) > d:
                    false.setdefault('smaller', (n,b,d,a,tuple(W)))
    for c, Q in shadows.items():
        if len(Q) > 1:
            false.setdefault('injective', (n,c,Q))
    for p, a in D.items():
        need(0 < own[p] <= a, n, p, a, own[p])
        for q, b in D.items():
            if p < q:
                if own[p] == own[q]:
                    need(rho(n,p*q) <= own[p] <= min(a,b), n,p,q)
                if p*q < n and rho(n,p*q) > min(a,b):
                    false.setdefault('modular', (n,p,a,q,b,rho(n,p*q)))
    # Start the clique with representatives of every nonterminal forced row.
    rough = [a for a in range(1,n-1) if all(p>a for p in factors(n-a))]
    reps = [factors(n-a)[0] for a in rough]
    for p, a in zip(reps, rough):
        need(D[p] == a, n, p, a, D.get(p))
    Q = list(reps)
    for p in sorted(D, key=lambda p: (D[p],p)):
        if p not in Q and all(rho(n,p*q)>min(D[p],D[q]) for q in Q):
            Q.append(p)
    need(all(rho(n,p*q)>min(D[p],D[q]) for i,p in enumerate(Q) for q in Q[i+1:]),n,Q)
    low = sum((Fraction(1,D[p]) for p in Q),Fraction(1,n-1))
    actual = sum((Fraction(1,a) for a in B[1:]),Fraction(0))
    need(low <= actual,n,Q,low,actual)
    return false, low, actual


if __name__ == '__main__':
    first = {}
    for n in range(2, 241):
        F, _, _ = replay(n)
        for key,value in F.items():
            first.setdefault(key,value)
    need(first['unqualified'] == (8,5,3,2,2),first)
    need(first['injective'] == (19,1,{2:(12,7,5),3:(14,5,4)}),first)
    need(first['smaller'] == (20,11,3,5,(5,)),first)
    need(first['modular'] == (11,2,1,3,2,5),first)
    need(rho(12,6)==6 and rho(5,6)==5, 'positive boundary')
    need(scan(2)[0]==[0,1], 'smallest endpoint')
    need(replay(8)[1]==replay(8)[2], 'non-rough demand adds exact weight')
    print('239 complete anchored endpoints; independent gcd/factor scans and exact rational clique checks PASS')
    print('first witnesses:', first)
