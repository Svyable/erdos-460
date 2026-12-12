#!/usr/bin/env python3
"""Exact centered determinant and chronological-row controls; no asymptotic inference."""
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
                  strict_centered_gain=0, delayed_classes=0)
    for n in range(2, limit + 1):
        owners, tau = owner_scan(n, factors)
        require(owners == direct_scan(n), ("independent scans", n))
        counts["endpoints"] += 1
        primes = [p for p in range(2, min(43, n) + 1) if factors[p] == [p]]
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
                        counts["delayed_classes"] += 1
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
    require(tuple(counts[k] for k in ("endpoints", "profiles", "nonzero_shift",
                                    "multi_label", "mixed_profiles")) ==
            (799, 7783, 6888, 18, 12), "actual profile replay counts changed")
    require(counts["strict_centered_gain"] > 0 and
            counts["delayed_classes"] == counts["profiles"],
            "new centered and chronological mechanisms must be exercised")
    print("CENTERED_PROFILE_REPLAY_PASS", counts)


if __name__ == "__main__":
    run()
