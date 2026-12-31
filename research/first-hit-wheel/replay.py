#!/usr/bin/env python3
"""Independent finite checks for the signed-wheel first-hit bridge.

The two sets are computed separately from direct gcd comparisons.  This is a
finite replay, not a proof of any unrestricted or asymptotic statement.  All
checks remain active when Python is run with -O.
"""

from collections import Counter
from fractions import Fraction
from math import gcd, isqrt, prod
import json


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def prime(k):
    return k >= 2 and all(k % p for p in range(2, isqrt(k) + 1))


def wheel(M, Y):
    return all(M % p == 0 for p in range(2, Y + 1) if prime(p))


def prefix(n, D):
    """First hits use all eligible predecessors; greedy uses chosen ones."""
    offsets = range(1, min(D, n - 1) + 1)
    eligible = tuple(d for d in offsets if gcd(n - d, n) == 1)
    first = frozenset(
        d for d in eligible
        if all(gcd(n - d, n - a) == 1 for a in eligible if a < d)
    )
    selected = [0] if n > 0 else []
    for d in offsets:
        if all(gcd(n - d, n - a) == 1 for a in selected):
            selected.append(d)
    chosen = frozenset(d for d in selected if d > 0)
    require(first <= chosen, ("first-hit soundness", n, D))
    return eligible, first, chosen


def weight(support, D):
    return sum((Fraction(1, d) for d in support if d <= D), Fraction())


def prime_tail(s, Y):
    return sum((Fraction(1, p) for p in range(s + 1, Y + 1) if prime(p)), Fraction())


def obstruction(n, d, eligible):
    if not 0 < d < n:
        return {"kind": "outside_strict_positive_scan"}
    anchor_gcd = gcd(n - d, n)
    if anchor_gcd != 1:
        return {"kind": "anchor", "gcd": anchor_gcd}
    for a in eligible:
        if a < d and gcd(n - d, n - a) != 1:
            return {"kind": "eligible_predecessor", "a": a,
                    "gcd": gcd(n - d, n - a)}
    return None


def hypotheses(sign, M, Y, s, p):
    return {"wheel": wheel(M, Y), "height": Y < M,
            "shift": (2 <= s if sign == "+" else 0 < s),
            "prime_above_shift": s < p, "prime": prime(p),
            "cutoff": (s + p <= Y if sign == "+" else p <= Y)}


def main():
    counts = Counter()
    cutoffs = list(range(32)) + [37, 43, 53, 67, 83, 101, 127]
    for Y in cutoffs:
        P = prod(p for p in range(2, Y + 1) if prime(p))
        centers = sorted({P * (Y // P + 1) * k for k in (1, 2, 5)})
        for M in centers:
            require(Y < M and wheel(M, Y), ("invalid wheel", M, Y))
            for s in range(min(Y, 16) + 1):
                n = M + s
                _, first, chosen = prefix(n, Y)
                counts["positive_prefixes"] += 1
                counts["direct_first_hits"] += len(first)
                if s == 0:
                    expected = frozenset({1}) if Y else frozenset()
                    require(first == chosen == expected, ("zero shift", M, Y))
                    counts["zero_unit_prefixes"] += 1
                elif s == 1:
                    expected = frozenset(d for d in (1, 2) if d <= Y)
                    require(first == chosen == expected, ("unit shift", M, Y))
                    counts["zero_unit_prefixes"] += 1
                else:
                    for p in range(s + 1, Y - s + 1):
                        if prime(p):
                            require(s + p in first, ("positive prime", M, Y, s, p))
                            counts["positive_prime_first_hits"] += 1
                    for d in range(2 * s + 1, Y + 1):
                        expected = prime(d - s)
                        require((d in first) == (d in chosen) == expected,
                                ("positive exact tail", M, Y, s, d))
                        counts["positive_tail_equivalences"] += 1
                    # Stronger exploratory characterization, recorded separately.
                    for d in range(s + 1, Y + 1):
                        expected = d == s + 1 or (prime(d - s) and s < d - s)
                        require((d in first) == expected,
                                ("positive first-hit transient", M, Y, s, d))
                        counts["positive_stronger_equivalences"] += 1
                    require(prime_tail(s, Y - s) / 2 <= weight(first, Y),
                            ("positive rational weight", M, Y, s))
                    counts["rational_weight_bounds"] += 1
                    D = min(Y, isqrt(n - 1))
                    require(prime_tail(s, D - s) / 2 <= weight(first, D),
                            ("positive sqrt prefix weight", M, Y, s, D))
                    counts["sqrt_weight_bounds"] += 1
            for s in range(1, min(Y - 1, 16) + 1):
                n = M - s
                D = Y - s
                _, first, chosen = prefix(n, D)
                counts["negative_prefixes"] += 1
                counts["direct_first_hits"] += len(first)
                for p in range(s + 1, Y + 1):
                    if prime(p):
                        d = p - s
                        require(d in first, ("negative prime", M, Y, s, p))
                        require(all((n - d) % q != 0 for q in range(2, d + 1) if prime(q)),
                                ("negative roughness", M, Y, s, p))
                        counts["negative_prime_first_hits"] += 1
                for d in range(1, D + 1):
                    if s * s < s + d:
                        expected = prime(s + d)
                        require((d in first) == (d in chosen) == expected,
                                ("negative exact tail", M, Y, s, d))
                        counts["negative_tail_equivalences"] += 1
                require(prime_tail(s, Y) <= weight(first, D),
                        ("negative rational weight", M, Y, s))
                counts["rational_weight_bounds"] += 1
                Ds = min(D, isqrt(n - 1))
                require(prime_tail(s, min(Y, s + Ds)) <= weight(first, Ds),
                        ("negative sqrt prefix weight", M, Y, s, Ds))
                counts["sqrt_weight_bounds"] += 1

    # Each row drops exactly one named bridge hypothesis.
    fixtures = [
        ("+", 6, 3, 1, 2, "shift"),
        ("+", 6, 2, 0, 2, "shift"),
        ("+", 7, 5, 2, 3, "wheel"),
        ("+", 30, 5, 3, 2, "prime_above_shift"),
        ("+", 8, 2, 2, 3, "cutoff"),
        ("+", 0, 5, 2, 3, "height"),
        ("+", 2310, 11, 2, 9, "prime"),
        ("-", 6, 2, 0, 2, "shift"),
        ("-", 6, 3, 2, 2, "prime_above_shift"),
        ("-", 8, 2, 1, 5, "cutoff"),
        ("-", 7, 5, 1, 3, "wheel"),
        ("-", 0, 3, 1, 2, "height"),
        ("-", 30, 5, 1, 4, "prime"),
    ]
    falsifiers = []
    for sign, M, Y, s, p, missing in fixtures:
        hs = hypotheses(sign, M, Y, s, p)
        require({key for key, value in hs.items() if not value} == {missing},
                ("fixture does not drop exactly one hypothesis", sign, M, Y, s, p, hs))
        n = M + s if sign == "+" else max(M - s, 0)
        d = s + p if sign == "+" else max(p - s, 0)
        eligible, first, chosen = prefix(n, d)
        require(d not in first, ("missing-hypothesis fixture unexpectedly survived", sign, n, d))
        witness = obstruction(n, d, eligible)
        require(witness is not None, ("fixture lacks direct witness", n, d))
        falsifiers.append({"sign": sign, "M": M, "Y": Y, "s": s, "p": p,
                           "d": d, "dropped": missing, "selected": d in chosen,
                           "obstruction": witness})

    transient_controls = []
    for label, n, d, expected_first, expected_selected in [
        ("positive unit translate is not prime", 32, 3, True, True),
        ("positive small prime translate may fail", 33, 5, False, False),
        ("negative composite transient", 27, 1, True, True),
        ("negative selected composite outside first round", 223092863, 18, False, True),
        ("general selected offset outside first round", 73, 8, False, True),
    ]:
        eligible, first, chosen = prefix(n, d)
        require((d in first) == expected_first and (d in chosen) == expected_selected,
                ("transient fixture", label, n, d))
        transient_controls.append({"label": label, "n": n, "d": d,
                                   "first_hit": d in first, "selected": d in chosen,
                                   "first_hit_obstruction": obstruction(n, d, eligible)})
    report = {
        "status": "PASS",
        "scope": "finite direct-gcd replay; no asymptotic or all-input conclusion",
        "cutoffs": cutoffs,
        "shift_cap": 16,
        "wheel_multipliers": [1, 2, 5],
        "counts": dict(sorted(counts.items())),
        "single_hypothesis_falsifiers": falsifiers,
        "transient_controls": transient_controls,
    }
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
