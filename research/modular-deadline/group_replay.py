#!/usr/bin/env python3
"""Finite, exact replay; no asymptotic conclusion is inferred."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import gcd, prod

LIMIT = 619
FACTORS = [frozenset() for _ in range(LIMIT + 1)]
for p in range(2, LIMIT + 1):
    if not FACTORS[p]:
        for m in range(p, LIMIT + 1, p):
            FACTORS[m] = FACTORS[m] | {p}


def need(condition, message):
    if not condition:
        raise AssertionError(message)


def rho(n, modulus):
    return 1 + (n - 1) % modulus


def deadlines(n):
    result = {}
    for a in range(1, n):
        factors = FACTORS[n - a]
        small = frozenset(p for p in factors if p <= a)
        valid = factors if not small else small if len(small) == 1 else ()
        for p in valid:
            if n % p:
                result.setdefault(p, a)
    return result


def scan_gcd(n):
    selected = [0]
    for a in range(1, n):
        if all(gcd(n - a, n - b) == 1 for b in selected):
            selected.append(a)
    return selected


def scan_factors(n):
    selected = [0]
    owners = {p: 0 for p in FACTORS[n]}
    for a in range(1, n):
        if not any(p in owners for p in FACTORS[n - a]):
            selected.append(a)
            owners.update((p, a) for p in FACTORS[n - a])
    return selected, owners


def compatible(n, modulus, deadline, anchor=True):
    return any(not anchor or gcd(n, c) == 1
               for c in range(rho(n, modulus), deadline + 1, modulus))


def feasible_groups(n, ds, anchor=True):
    result = set()
    for c in range(1, n):
        if anchor and gcd(n, c) != 1:
            continue
        eligible = sorted(p for p, d in ds.items()
                          if c <= d and (n - c) % p == 0)
        for size in range(1, len(eligible) + 1):
            result.update(combinations(eligible, size))
    return result


def maximum_clique(n, ds):
    # Clique in incompatibility = independent set in compatibility.
    ps = sorted(ds)
    neighbors = []
    for p in ps:
        mask = 0
        for j, q in enumerate(ps):
            if p != q and compatible(n, p * q, min(ds[p], ds[q])):
                mask |= 1 << j
        neighbors.append(mask)
    @lru_cache(None)
    def visit(mask):
        if not mask:
            return F(0)
        bit = mask & -mask
        i = bit.bit_length() - 1
        rest = mask ^ bit
        return max(visit(rest), F(1, ds[ps[i]]) + visit(rest & ~neighbors[i]))
    return visit((1 << len(ps)) - 1)


def triple_obstruction(n, ds, anchor):
    ps = sorted(ds)
    for i, p in enumerate(ps):
        for j in range(i + 1, len(ps)):
            q = ps[j]
            if not compatible(n, p * q, min(ds[p], ds[q]), anchor):
                continue
            for r in ps[j + 1:]:
                modulus = p * q * r
                if modulus >= n:
                    break
                if (compatible(n, p * r, min(ds[p], ds[r]), anchor)
                    and compatible(n, q * r, min(ds[q], ds[r]), anchor)
                    and rho(n, modulus) > min(ds[p], ds[q], ds[r])):
                    return (p, q, r)
    return None


def main():
    cache = {}
    for n in range(2, LIMIT + 1):
        ds = deadlines(n)
        cache[n] = ds
        b1 = scan_gcd(n)
        b2, owners = scan_factors(n)
        need(b1 == b2, ("independent scans", n))
        need(b1[0] == 0 and b1[-1] == n - 1, ("boundary", n))
        groups = {}
        for p, d in ds.items():
            need(p in owners and 0 < owners[p] <= d, ("deadline", n, p))
            groups.setdefault(owners[p], []).append(p)
        for c, ps in groups.items():
            modulus = prod(ps)
            need((n - c) % modulus == 0, ("owner product", n, c))
            need(rho(n, modulus) <= c <= min(ds[p] for p in ps),
                 ("owner residue", n, c))

    n = 73
    ds = cache[n]
    need(ds == {2:1, 3:1, 5:8, 7:24, 11:62, 13:60, 17:56,
                19:54, 23:50, 29:44, 31:42, 37:36, 41:32, 43:30,
                47:26, 53:20, 59:14, 61:12, 67:6, 71:2}, "n73 deadlines")
    groups = feasible_groups(n, ds)
    need({g for g in groups if len(g) > 1} == {(2, 3), (5, 7), (5, 13)},
         "n73 complete nonsingleton group list")
    weights = {p: F(1, d) for p, d in ds.items()}
    weights.update({3: F(0), 5: F(13, 120), 7: F(1, 60), 13: F(1, 60)})
    for group in groups:
        need(sum((weights[p] for p in group), F(0)) <= F(1, min(ds[p] for p in group)),
             ("group dual capacity", group))
    clique = maximum_clique(n, ds)
    dual = sum(weights.values(), F(0))
    need(clique == F(1505621717, 670269600), "n73 full anchor clique")
    need(dual == F(1516792877, 670269600), "n73 exact dual")
    need(dual - clique == F(1, 60), "strict exact improvement")
    selected = scan_gcd(n)
    need(selected == [0,1,2,6,8,12,14,20,24,26,30,32,36,42,44,50,54,56,62,72],
         "n73 complete genuine history")
    actual = sum((F(1, a) for a in selected if a), F(0))
    need(actual - dual - F(1, 72) == F(1, 40), "n73 remaining genuine gap")

    n = 619
    ds = cache[n]
    need([ds[p] for p in (5, 7, 11)] == [54, 38, 36], "n619 deadlines")
    need(5 * 7 * 11 == 385 < n and rho(n, 385) == 234 > 36,
         "below-cutoff triple obstruction")
    for p, q, c in [(5, 7, 24), (5, 11, 14), (7, 11, 3)]:
        need(rho(n, p * q) == c <= min(ds[p], ds[q]) and gcd(n, c) == 1,
             ("anchor-compatible pair", p, q))
    _, owners = scan_factors(n)
    need([owners[p] for p in (5, 7, 11)] == [14, 38, 14], "n619 genuine owners")
    for anchor, expected in [(False, (614, (3, 7, 17))),
                             (True, (619, (5, 7, 11)))]:
        found = None
        for endpoint in range(2, LIMIT + 1):
            witness = triple_obstruction(endpoint, cache[endpoint], anchor)
            if witness is not None:
                found = (endpoint, witness)
                break
        need(found == expected, ("exhaustive first below-cutoff triple", anchor, found))
    need(rho(12, 6) == 6 and rho(5, 6) == 5, "least POSITIVE residue boundaries")
    need(scan_gcd(2) == [0, 1], "smallest endpoint")
    print("n=73 full anchor clique beaten by exact rational group certificate: gain 1/60")
    print("n=619 first anchor-compatible below-cutoff triple obstruction: product 385, residue 234, deadline 36")
    print("618 complete strict anchored endpoints: independent gcd/factor scans and deadlines PASS")


if __name__ == "__main__":
    main()
