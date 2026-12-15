#!/usr/bin/env python3
"""Independent integer controls for OwnerSlotResultant.lean.

Actual histories use gcd. Determinants use signed integer arithmetic,
independent of the formal source's truncated natural gaps.
"""
from itertools import combinations
from math import gcd, isqrt, prod


def require(condition, witness):
    if not condition:
        raise AssertionError(witness)


def primes_to(bound):
    return [p for p in range(2, bound + 1)
            if all(p % d for d in range(2, isqrt(p) + 1))]


def history(n):
    selected = [0]
    for a in range(1, n):
        if all(gcd(n - a, n - b) == 1 for b in selected):
            selected.append(a)
    owner = {}
    for p in primes_to(n - 1):
        for b in selected:
            if (n - b) % p == 0:
                owner[p] = b
                break
    return selected, owner


def determinant(n, b, p, r, delta):
    return p * r * (n // p - n // r - delta) - (r - p) * (n - b)


def resultant(n, b, p, r, width):
    return prod(abs(determinant(n, b, p, r, delta))
                for delta in range(1 - width, width))


def verify_profile(n, b, p, r, width, labels, slots):
    require(n > b and p < r and (n - b) % p != 0,
            ("hypotheses", n, b, p, r))
    envelope = width * p * r + b * (r - p)
    factors = [abs(determinant(n, b, p, r, delta))
               for delta in range(1 - width, width)]
    require(len(factors) == 2 * width - 1, "factor count")
    require(all(0 < value < envelope for value in factors),
            ("factor envelope", n, b, p, r, width, factors))
    ticket = prod(labels)
    total = prod(factors)
    require(total % ticket == 0,
            ("product divisor", n, b, p, r, width, labels, slots))
    require(ticket < envelope ** (2 * width - 1),
            ("power bound", n, b, p, r, width, labels))
    for q, (j, k) in zip(labels, slots):
        require(0 <= j < width and 0 <= k < width and j < n // p and k < n // r,
                ("actual slots", n, b, p, r, q, j, k))
        require((n // p - j) % q == 0 and (n // r - k) % q == 0,
                ("actual cofactors", n, b, p, r, q, j, k))
        require(determinant(n, b, p, r, j - k) % q == 0,
                ("divisibility", n, b, p, r, q, j, k))
        for shift in (0, 1, 3):
            require(determinant(n, b, p, r, (j + shift) - (k + shift)) ==
                    determinant(n, b, p, r, j - k), "slot translation")


def actual_profiles():
    counts = dict(endpoints=0, profiles=0, labels=0,
                  different_slots=0, multi_label=0, chronological=0,
                  positive_windows=0)
    for n in list(range(2, 321)) + [397, 463, 577, 944]:
        selected, owner = history(n)
        counts["endpoints"] += 1
        target_primes = primes_to(min(n - 1, 47))
        by_owner = {b: [q for q, owned in owner.items() if owned == b]
                    for b in selected}
        for b in selected:
            if not by_owner[b]:
                continue
            for p, r in combinations(target_primes, 2):
                if owner[p] <= b:
                    continue
                for start, width in ((0, 1), (0, 3), (0, 7), (3, 3), (5, 5)):
                    labels, slots = [], []
                    for q in by_owner[b]:
                        j = start + (n // p - start) % q
                        k = start + (n // r - start) % q
                        if max(j, k) >= start + width or j >= n // p or k >= n // r:
                            continue
                        labels.append(q)
                        slots.append((j, k))
                        if b < n % p + p * j and b < n % r + r * k:
                            counts["chronological"] += 1
                    if not labels:
                        continue
                    verify_profile(n, b, p, r, start + width, labels, slots)
                    counts["profiles"] += 1
                    counts["labels"] += len(labels)
                    counts["different_slots"] += sum(j != k for j, k in slots)
                    counts["multi_label"] += len(labels) > 1
                    counts["positive_windows"] += start > 0
    return counts


def controls():
    n, b, p, r, width = 463, 1, 13, 17, 7
    selected, owner = history(n)
    labels = [2, 3, 7, 11]
    slots = [(n // p % q, n // r % q) for q in labels]
    require(b in selected and owner[p] > b and all(owner[q] == b for q in labels),
            "genuine equal-slot falsifier")
    require(prod(labels) == 462 > p * r + b * (r - p) == 225,
            "old envelope falsifier")
    verify_profile(n, b, p, r, width, labels, slots)
    require(determinant(43, 1, 2, 3, 0) == 0 and 42 % 2 == 0,
            "lateness required")
    require(gcd(42, 43 // 2 - 43 // 3) == 7 == 2 * 3 + 1, "strict boundary")

    selected, owner = history(29)
    require(owner[2] == 1 and owner[11] > 1, "repeated label genuine owner")
    repeated = 2 ** 8
    value = resultant(29, 1, 11, 13, 1)
    require(value == 56 and value % repeated != 0, "distinct labels required")
    require(3 > 29 // 11 and 4 > 29 // 13, "outside slot boundary")
    require(max(0, 29 // 11 - 3) % 2 == max(0, 29 // 13 - 4) % 2 == 0,
            "zero truncation incidence")
    require(determinant(29, 1, 11, 13, 3 - 4) % 2 != 0,
            "cofactor domain cannot be omitted")
    require(resultant(29, 1, 11, 13, 0) == 1, "empty span")
    require(prod([]) == 1, "empty product")
    verify_profile(29, 1, 11, 13, 1, [], [])
    changed = 0
    for shifted in (462, 464):
        _, perturbed_owner = history(shifted)
        if any(perturbed_owner[q] != 1 for q in labels):
            changed += 1
    require(changed == 2, "endpoint perturbation must alter owner data")
    return dict(old_envelope_falsifier=1, zero_factor=1, repeated_label=1,
                cofactor_domain=1, empty_span=1, empty_profile=1,
                endpoint_perturbations=changed)


if __name__ == "__main__":
    print("ACTUAL_PROFILES", actual_profiles())
    print("CONTROLS", controls())
    print("OWNER_SLOT_RESULTANT_REPLAY=PASS")
