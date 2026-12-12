#!/usr/bin/env python3
"""Exact finite all-mark annulus tests. No asymptotic parameter sampling."""
from fractions import Fraction
from math import gcd, isqrt


def check(ok, info):
    if not ok:
        raise AssertionError(info)


def factors(m):
    out = set()
    d = 2
    while d*d <= m:
        while m % d == 0:
            out.add(d)
            m //= d
        d += 1
    if m > 1:
        out.add(m)
    return out


def scan_gcd(n, anchor):
    selected = []
    for a in range(1, n):
        if anchor and gcd(n-a, n) != 1:
            continue
        if all(gcd(n-a, n-b) == 1 for b in selected):
            selected.append(a)
    return set(selected)


def scan_prime(n, anchor, fs):
    used = set(fs[n]) if anchor else set()
    out = set()
    for a in range(1, n):
        p = fs[n-a]
        if not p.intersection(used):
            out.add(a)
            used.update(p)
    return out


def mass(xs):
    return sum((Fraction(1, a) for a in xs), Fraction())


def main():
    fs = {m:factors(m) for m in range(1, 401)}
    scans = rows = bills = near_hits = missing = far_hits = 0
    for n in range(2, 401):
        A = set(range(1, n))
        sets = {}
        for b in (False, True):
            S = scan_gcd(n, b)
            check(S == scan_prime(n, b, fs), (n,b,"scan"))
            sets[b] = S
            scans += 1
        for G in (1,2,3,5,13):
            R = {a for a in A if all(a<G*p for p in fs[n-a])}
            direct = {a for a in A if all(a<G*d for d in range(2,n-a+1)
                                         if (n-a)%d == 0)}
            check(R == direct, (n,G,"relaxed prime/divisor equivalence"))
            for F in (1,2,4):
                Q = {a for a in A if all(F*a<p for p in fs[n-a])}
                N = R-Q
                check(Q<=R, (n,F,G,"deep inclusion"))
                # Independent literal row reconstruction over all prime labels.
                reconstruction = set()
                pairs = set()
                for p in range(2,n):
                    if fs[p] != {p}:
                        continue
                    for j in range(G):
                        k = n//p-j
                        m = p*k
                        if not 0<m<n:
                            continue
                        a = n-m
                        if p!=min(fs[m],default=n+1) or p>F*a:
                            continue
                        check(a==n%p+j*p, (n,F,G,p,j,"row identity"))
                        check(a<G*p and a in N, (n,F,G,p,j,"row membership"))
                        check(a not in reconstruction, (n,p,j,"duplicate offset"))
                        reconstruction.add(a)
                        pairs.add((p,j))
                check(reconstruction==N, (n,F,G,"complete near row table"))
                rows += len(A)
                near_hits += len(pairs)
                for b,S in sets.items():
                    check(Q<=S, (n,b,F,G,"deep forced"))
                    check(R-S<=N, (n,b,F,G,"missing annulus"))
                    missing += len(R-S)
                    for L,D in ((1,n-1),(2,isqrt(n-1)),
                                (max(1,isqrt(n-1)//2),isqrt(n-1)),
                                (n-1,n-1),(2,1)):
                        I={a for a in A if L<=a<=D}
                        sel=S&I
                        relaxed=R&I
                        near=N&I
                        far=sel-R
                        labels=[min(fs[n-a]) for a in far]
                        check(len(labels)==len(set(labels)),
                              (n,b,F,G,L,D,"distinct far primes"))
                        check(all(G*min(fs[n-a])<=a for a in far),
                              (n,b,F,G,L,D,"far label budget"))
                        check(G*mass(far)<=mass(labels),
                              (n,b,F,G,L,D,"far reciprocal bill"))
                        check(mass(relaxed)<=mass(sel)+mass(near),
                              (n,b,F,G,L,D,"first sandwich"))
                        check(G*mass(sel)<=G*mass(relaxed)+mass(labels),
                              (n,b,F,G,L,D,"second sandwich"))
                        bills += 1
                        far_hits += len(far)
    # Actual rejection with earlier positive owner, not the anchor.
    n,a,F,G=10,7,1,3
    S=scan_gcd(n,True)
    check(gcd(n-a,n)==1 and a not in S and 1 in S and
          gcd(n-a,n-1)>1 and a<G*3 and 3<=F*a,
          "falsifier: relaxed alone does not force")
    # Equality at both boundaries, unit, repeated least factor, strict cutoff.
    check(not 6<3*2, "lower equality excluded")
    check(7<3*7 and not 1*7<7, "upper equality included in near")
    check(fs[1]==set(), "unit deep and relaxed")
    check(210%13+3*13==41 and 210-41==13**2 and
          min(fs[169])==13 and 41<4*13, "prime square row")
    check(13*(210//13-17)<=0, "nonpositive row excluded")
    check(missing>0 and far_hits>0 and near_hits>0, "nonvacuity")
    print("PASS",scans,"independent scans,",rows,"all-mark predicate checks,",
          bills,"exact weighted slices")
    print("PASS",near_hits,"least-factor rows;",missing,
          "relaxed rejected incidences;",far_hits,"far-charge incidences")
    print("PASS strict lower/upper equality, unit, prime square, nonpositive row, actual relaxed-not-forced falsifier")


if __name__=="__main__":
    main()
