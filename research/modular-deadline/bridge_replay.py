#!/usr/bin/env python3
"""Exact finite bridge checks; no asymptotic claim is inferred.

The harmonic-seed ceiling for timely columns assumes every penalty edge has
BOTH endpoints in that timely column set.  The n=5 falsifier demonstrates why
this hypothesis matters.  Minimality of that falsifier is asserted only among
edges whose endpoints are eligible nonterminal offsets.
"""
from fractions import Fraction as F
from math import gcd, isqrt

LIMIT = 131
FACTORS = [frozenset() for _ in range(LIMIT + 1)]
for p in range(2, LIMIT + 1):
    if not FACTORS[p]:
        for multiple in range(p, LIMIT + 1, p):
            FACTORS[multiple] = FACTORS[multiple] | {p}


def need(condition, label):
    if not condition:
        raise AssertionError(label)


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def eligible(n):
    return [a for a in range(1, n - 1) if gcd(n, n - a) == 1]


def incidence(n, a, c):
    return c <= a and gcd(n - a, n - c) > 1


def deadlines(n):
    result = {}
    for a in range(1, n):
        ps = FACTORS[n - a]
        small = frozenset(p for p in ps if p <= a)
        valid = ps if not small else small if len(small) == 1 else ()
        for p in valid:
            if n % p:
                result.setdefault(p, a)
    return result


def timely(n, ds):
    return [c for c in eligible(n)
            if all(c <= ds[p] for p in FACTORS[n - c])]


def scan(n):
    selected = [0]
    for a in range(1, n):
        if all(gcd(n - a, n - b) == 1 for b in selected):
            selected.append(a)
    return selected


def totals(n, test_slots):
    rows = eligible(n)
    need(set(test_slots) <= set(rows), ("eligible test slots", n))
    mass = sum((F(1, a) for a in rows), F(0))
    cost = sum((F(1, c) for c in test_slots), F(0))
    degree = sum((F(sum(incidence(n, a, c) for c in test_slots), a)
                  for a in rows), F(0))
    return mass, degree, cost


def degree_ceiling(mass, degree, cost):
    # The proof for arbitrary scale t and total penalty P is:
    # t A <= W + 2 P, A >= 2 L, P >= 0
    # ==> A(t L - P) <= W L - P(A - 2 L) <= W L.
    need(mass >= 0 and degree > 0 and degree >= 2 * mass,
         "finite degree hypothesis")
    return mass * cost / degree


def check_timely_bridges():
    for n in range(2, LIMIT + 1):
        ds = deadlines(n)
        cols = timely(n, ds)
        actual = scan(n)
        need(set(actual) - {0, n - 1} <= set(cols),
             ("every genuine owner is timely for every prime", n))
        if n == 2:
            need(eligible(n) == cols == [], "n2 has no nonterminal column")
            continue
        need(1 in cols, ("first positive column exists", n))
        need(all(ds[p] == 1 for p in FACTORS[n - 1]),
             ("first demand for every first-owner prime", n))
        need(all(c == 1 or gcd(n - 1, n - c) == 1 for c in cols),
             ("first owner isolated among timely columns", n))
        for a in range(1, n - 1):
            if all(p > a for p in FACTORS[n - a]):
                need(a in actual, ("rough candidate is genuinely selected", n, a))
                need(all(ds[p] <= a for p in FACTORS[n - a]),
                     ("all rough-owner primes meet its demand", n, a))
                need(all(c == a or gcd(n - a, n - c) == 1 for c in cols),
                     ("rough owner isolated among timely columns", n, a))
        if n % 2:
            rows = eligible(n)
            mass = sum((F(1, a) for a in rows), F(0))
            odd = sum((F(1, a) for a in rows if a % 2), F(0))
            even = mass - odd
            half_prefix = sum((F(1, b) for b in rows if 2 * b < n - 1), F(0))
            need(even == half_prefix / 2 and even <= mass / 2,
                 ("exact eligible harmonic doubling", n))
            load_one = sum((F(1, a) for a in rows if incidence(n, a, 1)), F(0))
            need(load_one >= odd > 0 and mass <= 2 * odd,
                 ("first-owner harmonic bottleneck", n))
            need(mass / load_one <= 2,
                 ("all harmonic scales with INTERNAL timely edges have net at most two", n))
    need(timely(3, deadlines(3)) == [1] and eligible(3) == [1],
         "n3 internal-edge boundary")
    print("Timely first/rough isolation and odd harmonic doubling: endpoints 2..131 PASS")


def check_external_edge_falsifier():
    # The first possible subsidy here is sought only within the eligible window.
    first = None
    for n in range(3, 6):
        if any(c != 1 and gcd(n - 1, n - c) > 1 for c in eligible(n)):
            first = n
            break
    need(first == 5, "first eligible external-edge subsidy of owner one")
    n = 5
    rows = eligible(n)
    cols = timely(n, deadlines(n))
    need(rows == [1, 2, 3] and cols == [1, 2], "n5 eligible versus timely")
    need(scan(n) == [0, 1, 2, 4], "n5 genuine anchored history")
    charges = {1: F(2), 2: F(1, 2), 3: F(1, 3)}
    edge = (1, 3)
    penalty = F(4, 3)
    need(gcd(n - edge[0], n - edge[1]) > 1
         and set(edge) <= set(rows) and not set(edge) <= set(cols),
         "the penalty edge is eligible, conflicting, and external to timely columns")
    for c in cols:
        load = sum((charges[a] for a in rows if incidence(n, a, c)), F(0))
        capacity = F(1, c) + (penalty if c in edge else F(0))
        need(load <= capacity, ("external-edge certificate capacity", c))
    need(sum(charges.values(), F(0)) - penalty == F(3, 2),
         "n5 exact net")
    need(sum(charges.values(), F(0)) - penalty + F(1, 4) == F(7, 4),
         "n5 complete exact mass")
    need(charges[1] + charges[3] == F(7, 3) > 1,
         "without the external edge beta1=1 and scale1 fails")
    print("n5 external-edge falsifier: beta1=1 with harmonic scale1 is feasible; net 3/2 PASS")


def check_incidence_degree_walls():
    first = None
    for n in range(2, 18):
        rows = eligible(n)
        if not rows:
            continue
        mass, degree, cost = totals(n, rows)
        if degree >= 2 * mass:
            first = n
            break
    need(first == 17, "first endpoint for the all-slot kappa-two degree test")
    mass, degree, cost = totals(17, eligible(17))
    need(mass == cost == F(1195757, 360360), "n17 harmonic mass")
    need(degree == F(2751127, 360360), "n17 complete incidence degree")
    need(degree - 2 * mass == F(39957, 40040), "n17 degree surplus")
    ceiling = degree_ceiling(mass, degree, cost)
    need(ceiling == F(1429834803049, 991396125720), "n17 scale-independent ceiling")
    actual = scan(17)
    need(actual == [0, 1, 2, 4, 6, 10, 16], "n17 genuine history")
    need(sum((F(1, a) for a in actual[1:]), F(0)) == F(499, 240),
         "n17 actual mass")
    need(ceiling + F(1, 16) < F(151, 100) < F(499, 240),
         "n17 strict seed wall")

    first_prime = None
    for n in range(3, 30, 2):
        if not prime(n):
            continue
        odd_slots = list(range(1, n - 1, 2))
        harmonic, actual_degree, odd_harmonic = totals(n, odd_slots)
        parity_degree = F(n - 1, 4) + odd_harmonic / 2
        counted = sum((F((a + 1) // 2, a) for a in odd_slots), F(0))
        need(parity_degree == counted <= actual_degree,
             ("parity incidence lower bound", n))
        if parity_degree >= 2 * harmonic and first_prime is None:
            first_prime = n
    need(first_prime == 29, "first odd prime for the parity-only degree formula")
    harmonic, _, odd_harmonic = totals(29, list(range(1, 28, 2)))
    parity_degree = F(28, 4) + odd_harmonic / 2
    need(parity_degree - 2 * harmonic == F(1640988301, 4461857400),
         "n29 parity surplus")
    need(degree_ceiling(harmonic, parity_degree, odd_harmonic) + F(1, 28) < F(8, 7),
         "n29 closed-form ceiling")

    n = 131
    need(prime(n), "n131 prime endpoint")
    harmonic, actual_degree, odd_harmonic = totals(n, list(range(1, n - 1, 2)))
    parity_degree = F(n - 1, 4) + odd_harmonic / 2
    need(actual_degree >= parity_degree, "n131 parity incidence")
    need(degree_ceiling(harmonic, parity_degree, odd_harmonic) + F(1, n - 1) < F(1, 2),
         "UNFILTERED all-anchor harmonic seed ceiling below one half")
    need(scan(n)[:4] == [0, 1, 2, 4], "n131 actual mass already at least seven quarters")
    print("UNFILTERED degree walls: n17 full incidence; n29 first parity prime; n131 ceiling below 1/2 PASS")


def main():
    check_timely_bridges()
    check_external_edge_falsifier()
    check_incidence_degree_walls()


if __name__ == "__main__":
    main()

