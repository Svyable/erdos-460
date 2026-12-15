#!/usr/bin/env python3
"""Exact first-principles controls for the forced-owner mask.

No factorization of the enormous endpoint is assumed: the mask is checked
at every relevant small prime, and the selected prefix is recomputed by gcd.
"""
from fractions import Fraction
from math import gcd, isqrt, prod


def require(ok, label):
    if not ok:
        raise AssertionError(label)


def prime(p):
    return p >= 2 and all(p % q for q in range(2, isqrt(p) + 1))


def scan(n, limit):
    selected = []
    for a in range(limit + 1):
        if all(gcd(n - a, n - b) == 1 for b in selected):
            selected.append(a)
    return selected


def endpoint(b, D, maximize=False):
    K = max(2, b)
    cap = b + 2 * D
    ps = [p for p in range(2, cap + 1) if prime(p)]
    M = prod(q for q in ps if q <= K)
    B = prod(q for q in ps if q > K)
    if maximize:
        scores = {}
        for p in ps:
            if K < p <= D:
                r = p % M
                scores[r] = scores.get(r, Fraction()) + Fraction(1, b + 2*p)
        residue = max(scores, key=lambda r: (scores[r], -r)) if scores else 1
    else:
        residue = 1
    k = (residue * pow(B, -1, M)) % M
    m = B * k
    if m <= cap**3:
        k += M * ((cap**3 - m) // (B * M) + 1)
        m = B * k
    n = m + b
    targets = [p for p in ps if K < p <= D and p % M == residue]
    return n, m, K, M, B, k, cap, ps, targets


def mask(n, b, K, p):
    m, a = n - b, b + 2 * p
    ps = [q for q in range(2, a + 1) if prime(q)]
    return (
        all((m - 1) % q == 0 for q in ps if q <= K),
        all((p - 1) % q == 0 for q in ps if q <= K),
        all(m % q == 0 for q in ps if q > K),
    )


def blockers(n, selected, a):
    return [c for c in selected if c < a and gcd(n - a, n - c) > 1]


def run():
    endpoints = rows = multi = 0
    for maximize in (False, True):
        for b in range(1, 9):
            for D in (17, 31, 43, 47, 71, 101, 211):
                n, m, K, M, B, k, cap, ps, targets = endpoint(b, D, maximize)
                residue = m % M
                require(n == b + B*k and gcd(residue, M) == 1, "explicit CRT lift")
                require(m > cap**3 and cap < n, "strict height")
                require(all(m % q for q in ps if q <= b), "rough owner")
                selected = scan(n, cap)
                require(b in selected, "actual forced owner")
                for c in selected:
                    if c > b:
                        require(all(q <= K for q in ps if (c-b) % q == 0),
                                "shifted smooth support")
                for p in targets:
                    a = b + 2*p
                    require(all((m-p) % q == 0 for q in ps if q <= K),
                            "general common-residue mask")
                    if not maximize:
                        require(mask(n, b, K, p) == (True, True, True), "unit mask")
                    small = [q for q in ps if q <= a and (n-a) % q == 0]
                    require(small == [p], "unique small target prime")
                    require(blockers(n, selected, a) == [b], "unique actual blocker")
                    require(a not in selected and a < 4*p, "quarter-rough rejection")
                    require(a*a < n and a**3 < 64*n, "strict square and cube windows")
                    rows += 1
                if maximize:
                    whole = sum((Fraction(1, b+2*p) for p in ps if K < p <= D),
                                Fraction())
                    chosen = sum((Fraction(1, b+2*p) for p in targets), Fraction())
                    phi = sum(gcd(r, M) == 1 for r in range(M))
                    require(phi*chosen >= whole, "finite maximum-class budget")
                multi += len(targets) > 1
                endpoints += 1

    # This is the first D in this particular b=2 construction for which
    # the listed row charge exceeds the owner's reciprocal budget.
    first_D = next(D for D in range(3, 48)
                   if sum((Fraction(1, p+1) for p in range(3, D+1) if prime(p)),
                          Fraction()) > 1)
    require(first_D == 47, "first D within the fixed b=2 family")
    n, m, K, M, B, k, cap, ps, targets = endpoint(2, first_D)
    require(n == 11884370948172775385325268800679157, "explicit endpoint")
    charge = sum((Fraction(2, 2+2*p) for p in targets), Fraction())
    require(charge == Fraction(422153, 421344) and charge > 1, "owner overcharge")
    require(scan(n, cap) == [0, 1, 2, 4, 6, 10, 18, 34, 66], "exact prefix")

    # Each of the three mask clauses matters, on actual greedy histories.
    require(mask(212, 2, 2, 3) == (False, True, True), "remove owner residue")
    require(2 not in scan(212, 8), "owner no longer selected")
    require(mask(5008, 3, 3, 5) == (True, False, True), "remove target residue")
    require(blockers(5008, scan(5008, 13), 13) == [1, 3], "extra positive owner")
    require(mask(27, 2, 2, 5) == (True, True, False), "remove large prime mask")
    require(blockers(27, scan(27, 12), 12) == [0, 2], "anchor returns")
    require(2 not in scan(n + 1, cap), "adjacent endpoint destroys owner")
    require(blockers(105, scan(105, 6), 6) == [0], "zero-owner anchor boundary")
    n3, m3, K3, M3, _, _, cap3, _, targets3 = endpoint(3, 17, True)
    require(m3 % M3 == 5 and targets3 == [5, 11, 17], "maximizing residue distinct from one")

    print("PASS:", endpoints, "actual mask endpoints;", rows,
          "unique-blocker target rows;", multi, "multirow fixtures")
    print("b=2, first family D=47, n=" + str(n))
    print("normalized unique-owner charge=" + str(charge))
    print("mask deletion, anchor, strict boundary and endpoint perturbation PASS")


if __name__ == "__main__":
    run()
