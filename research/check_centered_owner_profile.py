#!/usr/bin/env python3
"""Exact owner-quotient adjacency and centered profiles; no asymptotic inference."""
from collections import defaultdict
from math import gcd, prod


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def factor_table(limit):
    factors = [[] for _ in range(limit + 1)]
    for p in range(2, limit + 1):
        if not factors[p]:
            for m in range(p, limit + 1, p):
                factors[m].append(p)
    return factors


def direct_scan(n):
    selected = []
    for d in range(n):
        if all(gcd(n - d, n - b) == 1 for b in selected):
            selected.append(d)
    return selected


def owner_scan(n, factors):
    tau = [n] * (n + 1)
    selected = []
    for d in range(n):
        if all(tau[q] == n for q in factors[n - d]):
            selected.append(d)
            for q in factors[n - d]:
                tau[q] = d
    return selected, tau


def check_modulus(n, b, p, r, h, modulus):
    """h = left slot minus right slot. Arithmetic uses signed Python ints."""
    mark = n - b
    gap = n // p - n // r
    require(0 < p < r and gcd(p, r) == 1, ("coprime targets", p, r))
    require(0 <= b < n and mark % p != 0, ("late target", n, b, p))
    require(modulus > 0 and mark % modulus == 0 and (gap - h) % modulus == 0,
            ("actual common modulus", n, b, p, r, h, modulus))
    determinant = b * (r - p) + p * (n % r) - r * (n % p) - p * r * h
    centered = p * r + abs(b * (r - p) - p * r * h)
    envelope = p * r * (abs(h) + 1) + b * (r - p)
    require(determinant != 0, ("zero determinant", n, b, p, r, h))
    require(determinant % modulus == 0, ("divisibility", n, b, p, r, h, modulus))
    require(modulus <= abs(determinant) < centered <= envelope,
            ("bound", n, b, p, r, h, modulus, determinant, centered, envelope))
    # Check both natural-number balance orientations independently of divisibility.
    s, t = max(h, 0), max(-h, 0)
    left = p * (n % r) + b * (r - p) + p * r * t
    right = r * (n % p) + p * r * s
    if s <= gap + t:
        require(p * r * (gap + t - s) + right == (r - p) * mark + left,
                ("forward balance", n, b, p, r, h))
    else:
        require(p * r * (s - gap - t) + (r - p) * mark + left == right,
                ("reverse balance", n, b, p, r, h))
    return determinant, centered, envelope


def run():
    limit, window = 800, 7
    factors = factor_table(limit)
    counts = dict(endpoints=0, profiles=0, nonzero_shift=0, multi_label=0,
                  mixed_profiles=0, arithmetic=0, coprime_composite=0,
                  strict_centered_gain=0, postowner_classes=0,
                  quotient_cases=0, quotient_positive=0, live_positive=0,
                  deadline_excluded=0)
    for n in range(2, limit + 1):
        owners, tau = owner_scan(n, factors)
        require(owners == direct_scan(n), ("independent scans", n))
        counts["endpoints"] += 1
        primes = [p for p in range(2, min(43, n) + 1) if factors[p] == [p]]
        # Exact adjacency: enumerate rows independently, then compare the quotient test.
        for b in owners:
            for q in factors[n - b]:
                if q < window:
                    continue
                m = (n - b) // q
                for p in primes:
                    rows = [j for j in range(window)
                            if j < n // p and b < n % p + j * p
                            and (n // p - j) % q == 0]
                    live_rows = [j for j in rows if n % p + j * p < tau[p]]
                    ell, k = m % p, m // p
                    canonical = b + q * ell
                    rhs = k > 0 and ell > 0 and canonical < window * p
                    live_rhs = rhs and canonical < tau[p]
                    require(bool(rows) == rhs and bool(live_rows) == live_rhs,
                            ("exact quotient adjacency", n, b, p, q, rows, live_rows))
                    require(all(n % p + j * p == canonical for j in rows),
                            ("canonical hit", n, b, p, q, rows))
                    require(len(rows) <= 1, ("large-label row uniqueness", n, b, p, q))
                    counts["quotient_cases"] += 1
                    counts["quotient_positive"] += bool(rows)
                    counts["live_positive"] += bool(live_rows)
                    counts["deadline_excluded"] += bool(rows) and not bool(live_rows)
        for b in owners:
            if b == 0:
                continue
            labels = [q for q in factors[n - b] if q > window]
            for ai, p in enumerate(primes):
                if tau[p] <= b:
                    continue
                for r in primes[ai + 1:]:
                    a, c = n // p, n // r
                    groups = defaultdict(list)
                    for q in labels:
                        i, j = a % q, c % q
                        if i >= window or j >= window or i >= a or j >= c:
                            continue
                        if n % p + i * p <= b or n % r + j * r <= b:
                            continue
                        require(tau[q] == b, ("owner provenance", n, b, q))
                        groups[i - j].append(q)
                    for h, shared in groups.items():
                        D, centered, crude = check_modulus(n, b, p, r, h, prod(shared))
                        counts["strict_centered_gain"] += centered < crude
                        # Same determinant for every label in this displacement class.
                        for q in shared:
                            i, j = a % q, c % q
                            dp, dr = n % p + i * p, n % r + j * r
                            require(D == p * (dr - b) - r * (dp - b),
                                    ("chronological balance", n, b, p, r, h, q))
                            require(0 < dp - b < window * p and
                                    0 < dr - b < window * r,
                                    ("delayed distances", n, b, p, r, h, q))
                        require(prod(shared) <= abs(D) < window * p * r,
                                ("delayed class bound", n, b, p, r, h))
                        counts["postowner_classes"] += 1
                        counts["profiles"] += 1
                        counts["nonzero_shift"] += h != 0
                        counts["multi_label"] += len(shared) >= 2
                    counts["mixed_profiles"] += len(groups) > 1

    # Separate arithmetic sweep includes coprime composite strides and gap-h<0.
    for n in range(2, 121):
        for b in range(min(n, 9)):
            for p in range(2, 13):
                if (n - b) % p == 0:
                    continue
                for r in range(p + 1, 17):
                    if gcd(p, r) != 1:
                        continue
                    for h in range(-3, 4):
                        check_modulus(n, b, p, r, h,
                                      gcd(n - b, n // p - n // r - h))
                        counts["arithmetic"] += 1
                        counts["coprime_composite"] += factors[p] != [p] or factors[r] != [r]

    owners, tau = owner_scan(287, factors)
    require(1 in owners and tau[11] == tau[13] == 1 and tau[17] > 1,
            "translated fixture must be an actual late-target owner")
    require(check_modulus(287, 1, 17, 19, 1, 143) == (-572, 644, 648),
            "translated multi-label fixture")
    # The same ticket cannot be copied to a neighboring endpoint.
    next_owners, next_tau = owner_scan(288, factors)
    require(next_owners == direct_scan(288) and (288 - 1) % 143 != 0,
            "endpoint perturbation must invalidate the old owner modulus")
    require(not (next_tau[11] == next_tau[13] == 1),
            "owner provenance is endpoint-specific")
    require((287 // 5 % 11 - 287 // 17 % 11,
             287 // 5 % 13 - 287 // 17 % 13) == (-3, 2), "mixed shifts")
    require(11 * 13 > 5 * 17 + (17 - 5), "equal-slot envelope falsifier")
    require(gcd(43 - 1, 43 // 2 - 43 // 3) == 7 == 2 * 3 + (3 - 2),
            "lateness boundary")
    require((43 - 1) % 2 == 0, "lateness hypothesis really fails")
    n, b, p, r = 1516, 1, 6, 10
    require(gcd(p, r) == 2 and (n - b) % p != 0, "coprimality mutation")
    require(b * (r - p) + p * (n % r) - r * (n % p) == 0,
            "zero-determinant mutation")
    require(gcd(n - b, n // p - n // r) == 101 > p * r + b * (r - p),
            "coprimality envelope falsifier")
    # Dropping chronology from the arithmetic row lemma fails even with prime strides.
    n, b, p, r, J = 43, 36, 2, 3, 1
    D, _, _ = check_modulus(n, b, p, r, 0, 7)
    require(n % p == n % r == 1 and D == 35 and
            7 > J * p * r and not (b < n % p),
            "chronological-row boundary; this b is not claimed to be an actual owner")
    # The deadline version rejects post-acquisition rows at the same actual owner.
    _, tau287 = owner_scan(287, factors)
    require(tau287[11] == 1 and tau287[19] == 2 and
            1 + 11 * (((287 - 1) // 11) % 19) == 78 > tau287[19],
            "post-acquisition carrier must not become a live demand row")
    require((465 - 28) % 19 == 0 and
            28 + 19 * (((465 - 28) // 19) % 13) == 218 < 17 * 13 and
            28 + 19 * ((465 // 19) % 13) == 237 > 17 * 13,
            "owner denominator cannot be replaced by endpoint")
    require((21 - 1) // 2 // 5 > 0 and ((21 - 1) // 2) % 5 == 0 and
            21 % 5 == 1, "positive remainder excludes owner self-hit")
    require((7 - 1) // 3 // 5 == 0 and ((7 - 1) // 3) % 5 > 0 and
            7 % 5 + 5 == 7 and 7 // 5 - 1 == 0,
            "positive quotient excludes zero cofactor at endpoint")
    require(25 % 2 + 3 * 2 == 7 and (25 // 2 - 3) % 3 == 0 and
            ((25 - 1) // 3) % 2 == 0,
            "dropping J<=q admits a later representative, not the canonical remainder")
    require(tuple(counts[k] for k in ("endpoints", "profiles", "nonzero_shift",
                                    "multi_label", "mixed_profiles")) ==
            (799, 7783, 6888, 18, 12), "actual profile replay counts changed")
    require(counts["strict_centered_gain"] > 0 and
            counts["postowner_classes"] == counts["profiles"],
            "centered refinement and chronological donor must be exercised")
    require(counts["live_positive"] > 0 and counts["deadline_excluded"] > 0,
            "the exact deadline must have positive and negative cases")
    require(tuple(counts[k] for k in ("quotient_cases", "quotient_positive",
                                    "live_positive", "deadline_excluded")) ==
            (823332, 16552, 5497, 11055), "quotient replay counts changed")
    print("CENTERED_AND_QUOTIENT_REPLAY_PASS", counts)


if __name__ == "__main__":
    run()
