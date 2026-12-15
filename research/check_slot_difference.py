#!/usr/bin/env python3
"""Independent gcd replay for the actual-owner slot-difference determinant.

Uses integer arithmetic, direct anchored greedy scans, and explicit failures.
No assertion statement is used: python -O runs the same checks.
Finite controls only; no analytic estimate or divergence conclusion.
"""
from collections import defaultdict
from itertools import combinations
from math import gcd, prod

def require(condition, message):
    if not condition:
        raise RuntimeError(message)

def prime_factors(n):
    result = []
    p = 2
    while p * p <= n:
        if n % p == 0:
            result.append(p)
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        result.append(n)
    return result

def prime(p):
    return p >= 2 and prime_factors(p) == [p]

def anchored_scan(n, horizon):
    selected = [0] if n else []
    for a in range(1, min(horizon + 1, n)):
        if all(gcd(n - a, n - b) == 1 for b in selected):
            selected.append(a)
    return selected

def replay_profile(n, b, p, r, labels, slots, reference, J,
                   selected=None):
    require(0 < p < r and prime(p) and prime(r), "target primes")
    require(0 <= b < n, "owner boundary")
    if selected is None:
        selected = anchored_scan(n, b)
    require(b in selected, "actual selected owner")
    require(all((n-a) % p for a in selected if a <= b),
            "target prime must be unacquired through owner")
    require(len(labels) == len(set(labels)), "distinct labels")
    require(len(labels) == len(slots), "label/slot arity")
    j0, k0 = reference
    require(0 <= j0 < J and 0 <= k0 < J, "reference slot bounds")
    require(j0 < n // p and k0 < n // r, "reference positive cofactors")
    dp0, dr0 = n % p + j0 * p, n % r + k0 * r
    require(b < dp0 and b < dr0, "strict reference chronology")
    h = j0 - k0
    for q, (j, k) in zip(labels, slots):
        require(prime(q) and (n-b) % q == 0, "owner prime incidence")
        require(0 <= j < J and 0 <= k < J, "label slot bounds")
        require(j < n // p and k < n // r, "positive label cofactors")
        require(j-k == h, "common signed slot difference")
        require((n // p-j) % q == 0 and (n // r-k) % q == 0,
                "cofactor incidence")
        require(b < n % p+j*p and b < n % r+k*r,
                "strict label chronology")
    Q = prod(labels)
    gap = n // p-n // r-h
    delta = p*r*gap-(r-p)*(n-b)
    x, y = p*(dr0-b), r*(dp0-b)
    require(delta == x-y, "determinant identity")
    require((n-b) % Q == 0 and gap % Q == 0, "product divisibilities")
    require(delta % Q == 0 and delta != 0, "nonzero divisible determinant")
    require(Q <= abs(delta), "exact determinant bound")
    require(Q < p*r*(abs(h)+1)+b*(r-p), "absolute-difference envelope")
    require(Q < p*r+abs(b*(r-p)-p*r*h), "centered envelope")
    require(Q < max(x, y), "strict legal-reference envelope")
    require(Q+p*b < J*p*r, "chronological uniform envelope")
    return h, gap, Q

def exhaustive_small():
    ps = [p for p in range(2, 32) if prime(p)]
    J = 5
    counts = defaultdict(int)
    for n in range(2, 501):
        horizon = min(n-1, J*31-1)
        selected = anchored_scan(n, horizon)
        owner = {}
        for b in selected:
            for q in prime_factors(n-b):
                require(q not in owner, "selected marks are pairwise coprime")
                owner[q] = b
        for b in selected:
            # Anchor is a legitimate owner for the arithmetic theorem.
            labels0 = prime_factors(n-b)
            for p, r in combinations(ps, 2):
                if owner.get(p, n) <= b or b >= J*p:
                    continue
                refs = defaultdict(list)
                for j in range(min(J, n//p)):
                    dp = n%p+j*p
                    if dp <= b:
                        continue
                    for k in range(min(J, n//r)):
                        if n%r+k*r > b:
                            refs[j-k].append((j, k))
                for h, pairs in refs.items():
                    labels, slots = [], []
                    for q in labels0:
                        hit = next(((j, k) for j, k in pairs
                                    if (n//p-j) % q == 0
                                    and (n//r-k) % q == 0), None)
                        if hit is not None:
                            labels.append(q)
                            slots.append(hit)
                    # A reference need not correspond to an assigned label:
                    # the determinant depends only on the signed difference.
                    j0, k0 = pairs[0]
                    _, gap, _ = replay_profile(
                        n, b, p, r, labels, slots, (j0, k0), J, selected)
                    counts["profiles"] += 1
                    counts["nonempty" if labels else "empty"] += 1
                    counts["multi_label"] += len(labels) >= 2
                    counts["negative_difference"] += h < 0
                    counts["negative_quotient_difference"] += gap < 0
                    counts["zero_quotient_difference"] += gap == 0
                    counts["positive_owner"] += b > 0
    for name in ("profiles", "nonempty", "empty", "multi_label",
                 "negative_difference", "negative_quotient_difference",
                 "zero_quotient_difference", "positive_owner"):
        require(counts[name] > 0, "missing coverage: " + name)
    print("actual gcd profiles n=2..500, targets<=31, J=5:",
          dict(sorted(counts.items())))

def fixed_controls():
    # Quotient gap minus h can be negative or zero. Both must remain integers.
    replay_profile(23, 1, 3, 5, [2], [(5, 0)], (5, 0), 6)
    replay_profile(17, 1, 3, 5, [2], [(3, 1)], (3, 1), 4)
    # Empty family still has product 1; the independently valid reference matters.
    replay_profile(11, 1, 3, 7, [], [], (0, 0), 1)
    # Smallest unrestricted-slot failure when only p must be later than b.
    replay_profile(71, 1, 3, 5, [2, 5, 7],
                   [(11, 2), (13, 4), (16, 7)], (11, 2), 17)
    require(70 > 3*5+1*(5-3), "old equal-slot-envelope falsifier")
    # Both target primes later than b; no small-label or high-band claim.
    replay_profile(89, 1, 3, 5, [2, 11],
                   [(13, 1), (18, 6)], (13, 1), 19)
    require(22 > 17, "both-late old-envelope falsifier")
    # Actual late-through-H targets in one dyadic target block.
    n, p, r, J = 293047, 19, 31, 6
    selected = anchored_scan(n, J*r)
    require(all((n-a) % p and (n-a) % r for a in selected),
            "both target primes remain unacquired through H")
    replay_profile(n, 1, p, r, [3, 13, 17],
                   [(3, 0), (5, 2), (4, 1)], (3, 0), J, selected)
    require(663 > 601, "same-block old-envelope falsifier")
    # Large-label (q>J) exact CRT endpoint. Cofactor roughness is NOT asserted.
    n = 1167547395407652135161488434259583320522597720040865227177199852661134781
    selected = anchored_scan(n, 186)
    require(selected == [0, 1, 2, 18, 32], "CRT prefix")
    require(all((n-a) % 17 and (n-a) % 31 for a in selected),
            "CRT late targets")
    replay_profile(n, 1, 17, 31, [7, 11, 13],
                   [(3, 5), (1, 3), (2, 4)], (3, 5), 6, selected)
    require(1001 > 541, "negative-h old-envelope falsifier")
    print("fixed controls: negative/zero gap, empty family, signed difference, "
          "one-block chronology, large-label CRT PASS")

def falsifiers():
    # Dropping late acquisition permits a zero determinant even when every
    # row is strictly later than the actual owner.
    n, b, p, r, J = 421, 1, 2, 3, 8
    qs = [2, 5, 7]
    require(anchored_scan(n, b) == [0, 1], "late-deletion owner")
    require((n-b) % p == 0, "missing late condition is genuinely false")
    for q in qs:
        require((n-b) % q == 0 and (n//p-q) % q == 0
                and (n//r-q) % q == 0, "late-deletion incidence")
        require(b < n%p+q*p and b < n%r+q*r
                and q < n//r and q < J, "late-deletion strict rows")
    Q = prod(qs)
    require(p*r*(n//p-n//r)-(r-p)*(n-b) == 0, "zero determinant")
    require(Q+p*b >= J*p*r, "late-deletion falsifies uniform envelope")
    require(Q >= max(r*(n%p+2*p-b), p*(n%r+2*r-b)),
            "late-deletion falsifies sharp reference envelope")
    # Repeating a valid prime is not a product-of-distinct-primes certificate.
    n, b, p, r, j, k, J = 17, 1, 3, 5, 3, 1, 4
    Q = 2**6
    require((n-b) % 2 == 0 and (n//p-j) % 2 == 0
            and (n//r-k) % 2 == 0, "repeat incidence")
    require(Q+p*b >= J*p*r and Q >= p*r*(abs(j-k)+1)+b*(r-p),
            "repeated-label falsifier")
    # There is no common h if slots from different groups are pooled.
    n, b, p, r = 463, 1, 13, 17
    qs = [2, 3, 7, 11]
    slots = [(n//p % q, n//r % q) for q in qs]
    require(len({j-k for j, k in slots}) > 1, "different profile groups")
    require(prod(qs) > p*r+b*(r-p), "varying-h old-envelope falsifier")
    print("negative controls: late acquisition, distinct labels, common h PASS")

def minimal_old_bound_failures():
    # Complete small search: all endpoints through 89, all actual owners,
    # all target primes capable of meeting product >= old envelope, and all
    # positive legal slots (no arbitrary J cap). The scopes are explicit.
    ps = [p for p in range(2, 90) if prime(p)]
    first_p, first_both = None, None
    for n in range(2, 90):
        selected = anchored_scan(n, n-1)
        owner = {}
        for b in selected:
            for q in prime_factors(n-b):
                owner[q] = b
        for b in selected:
            if not b:
                continue
            qs = prime_factors(n-b)
            if len(qs) < 2:
                continue
            for p, r in combinations(ps, 2):
                old = p*r+b*(r-p)
                if owner.get(p, n) <= b or old > n-b:
                    continue
                groups = defaultdict(dict)
                for q in qs:
                    for j in range(n//p % q, n//p, q):
                        for k in range(n//r % q, n//r, q):
                            if n%p+j*p > b and n%r+k*r > b and j != k:
                                groups[j-k][q] = (j, k)
                for h, slots in groups.items():
                    if prod(slots) < old:
                        continue
                    if first_p is None:
                        first_p = n
                    if owner.get(r, n) > b and first_both is None:
                        first_both = n
    require(first_p == 71 and first_both == 89,
            "smallest genuine old-envelope failures")
    print("minimal old-envelope failures: p-late n=71; both-late n=89; "
          "unrestricted finite slots; no high-band or roughness claim")

if __name__ == "__main__":
    exhaustive_small()
    fixed_controls()
    falsifiers()
    minimal_old_bound_failures()
    print("all exact determinant controls PASS")
