#!/usr/bin/env python3
"""Finite controls for prime-shell roots, using trial division at one n per packet."""

from collections import Counter, defaultdict
from math import factorial, prod


def require(ok, *context):
    if not ok:
        raise RuntimeError(context)


def least_through(m, t):
    """Return None when no divisor in [2,t] exists. Never factor a huge endpoint."""
    return next((d for d in range(2, t + 1) if m % d == 0), None)


primes = [p for p in range(2, 1000) if least_through(p, p - 1) is None]


def shell_primes(a):
    return [t for t in primes if a <= t < 2 * a]


def check_bucket(n, a, g, owners):
    qs = sorted(owners)
    require(g > 0 and g % 2 == 0 and len(set(qs)) == len(qs), n, a, g, qs)
    require((n - g) % (2 * prod(qs)) == 0, "divisibility", n, a, g, qs)
    # The k smallest owners minimize the product over every k-element subset.
    lower = actual = 2
    for i, q in enumerate(qs):
        lower *= max(3, a - g) + 2 * i
        actual *= q
        require(lower <= actual <= n - g, "spacing", n, a, g, i, qs)


def check_packet(n, shells, counts):
    vertex = {t: a for a, ps in shells.items() for t in ps if n % t}
    local = defaultdict(list)
    pooled = defaultdict(list)
    for t, a in vertex.items():
        q = least_through(n - t, t)
        # Independent roughness test via the prohibited residue classes.
        rough = all(n % p != t % p for p in primes if p <= t)
        require(rough == (q is None), "roughness", n, t, q)
        if rough:
            counts["rough"] += 1
            continue
        require(q < t and q % 2 and n % q, "predecessor", n, t, q)
        if q >= a:
            require(vertex.get(q) == a, "internal", n, t, q)
            counts["internal"] += 1
            continue
        inside = any(b <= q < 2 * b for b in shells)
        require(inside == (q in vertex), "crossing", n, t, q)
        counts["cross" if inside else "outside"] += 1
        local[a, t - q].append(q)
        pooled[t - q].append(q)
    for (a, g), qs in local.items():
        check_bucket(n, a, g, qs)
    for g, qs in pooled.items():
        check_bucket(n, min(shells), g, qs)
    counts.update(packets=1, shell_buckets=len(local), packet_buckets=len(pooled))


def main():
    # One gap at the inclusive cutoff 2H, with equality in both inequalities.
    n, a, h = 38, 8, 4
    edges = [(t, least_through(n - t, t)) for t in shell_primes(a) if n % t]
    require(edges == [(11, 3), (13, 5)], edges)
    require(all(t - q == 2 * h for t, q in edges), edges)
    require(n - 2 * h == 2 * 3 * 5 == 5 * (5 + 1), edges)
    counts = Counter()
    # All single shells with 3 <= A <= 64, plus adjacent and separated bands.
    packets = [(a,) for a in range(3, 65)] + [(3, 6, 12, 24, 48), (4, 8, 32, 64)]
    for packet in packets:
        shells = {a: shell_primes(a) for a in packet}
        for n in range(2 * max(packet) + 2, 1025, 2):
            check_packet(n, shells, counts)
    print("even endpoints through 1024", dict(counts))

    # Retention uses primes in [a, 2a) and externality uses primes below a.
    # A full period of their product therefore tests every even residue class.
    residues = 0
    for a in range(3, 6):
        period = prod(p for p in primes if p < 2 * a)
        for n in range(2 * a + 2, 2 * a + 2 + period, 2):
            possible = all(n % t and least_through(n - t, a - 1) is not None
                           for t in shell_primes(a))
            require(not possible, "small-scale obstruction", a, n)
            residues += 1
    print("A = 3, 4, 5, impossible even residue classes", residues)

    # Witness centers for A = 6,...,17, then the periodic choice. Take N = 0.
    small = [16, 16, 18, 20, 172, 172, 28, 28, 26, 26, 26, 26]
    checked = 0
    for a in range(6, 501):
        c = small[a - 6] if a < 18 else 30 * ((a + 25) // 30) + 4
        n = c + (2 * a + 1) * factorial(2 * a + c)
        require(n > 2 * a and n % 2 == 0, "endpoint", a, c)
        for t in shell_primes(a):
            q = least_through(n - t, t)
            d = abs(t - c)
            require(n % t and d >= 2 and (a < 18 or d < a), "retention", a, t, c)
            require(q is not None and q < a and q == least_through(d, t),
                    "external", a, t, c, q)
            checked += 1
    print("495 factorial shells, external roots", checked)


if __name__ == "__main__":
    main()
