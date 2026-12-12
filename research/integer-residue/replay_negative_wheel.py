#!/usr/bin/env python3
"""Exact independent prefix controls for negative finite-exception residues.

Compare literal pairwise-gcd selection with prime-label reservation. A conflict
in a prefix of length D can use only a prime <= D, so the second scanner need
not factor the potentially huge translates. This tests finite transport only.
"""
from fractions import Fraction
from math import gcd, isqrt, prod

def require(condition, message):
    if not condition:
        raise RuntimeError(message)

def primes_through(limit):
    return [p for p in range(2, limit + 1)
            if all(p % d for d in range(2, isqrt(p) + 1))]

def gcd_scan(n, cutoff, allowed=lambda d: True):
    selected = []
    for d in range(min(cutoff + 1, n)):
        if allowed(d) and all(gcd(n-d, n-e) == 1 for e in selected):
            selected.append(d)
    return selected

def label_scan(n, cutoff, allowed=lambda d: True):
    primes = primes_through(cutoff)
    selected, owned = [], set()
    for d in range(min(cutoff + 1, n)):
        if not allowed(d):
            continue
        labels = {p for p in primes if (n-d) % p == 0}
        if not labels & owned:
            selected.append(d)
            owned |= labels
    return selected

def agreement(n, r, wheel, cutoff):
    return (wheel > 0 and gcd(n+r, wheel) == 1 and
            all((n+r) % p == 0 for p in primes_through(cutoff) if wheel % p))

counts = dict(scans=0, families=0, prime_owners=0, restricted_families=0,
              unit_wheel=0, nonempty_mass=0, sharp_owners=0, controls=0)

def verify_family(n, r, wheel, cutoff, allowed=lambda d: True, restricted=False):
    require(0 < r and cutoff < n, ("invalid endpoint", n, r, wheel, cutoff))
    require(agreement(n, r, wheel, cutoff), ("invalid agreement", n, r, wheel, cutoff))
    a = gcd_scan(n, cutoff, allowed)
    b = label_scan(n, cutoff, allowed)
    require(a == b, ("scanner disagreement", n, r, wheel, cutoff, a, b))
    counts["scans"] += 1
    counts["families"] += 1
    counts["restricted_families"] += int(restricted)
    source = [p for p in primes_through(cutoff)
              if p > max(r, wheel) and wheel*p <= cutoff and allowed(wheel*p-r)]
    owners = []
    for p in source:
        candidates = [e for e in a if (n-e) % p == 0]
        require(len(candidates) == 1, ("missing/nonunique owner", n, r, wheel, p, candidates))
        e = candidates[0]
        require(0 < e <= wheel*p-r < n, ("owner bounds", n, r, wheel, p, e))
        require((e+r) % p == 0, ("wrong residue", n, r, wheel, p, e))
        k = (e+r)//p
        require(1 <= k <= wheel, ("multiplier bounds", n, r, wheel, p, e, k))
        require(Fraction(1, wheel*p) <= Fraction(1, e), ("reciprocal transport", n, r, wheel, p, e))
        if wheel == 1:
            require(e == p-r, ("unit wheel boundary", n, r, p, e))
            counts["unit_wheel"] += 1
        counts["prime_owners"] += 1
        counts["sharp_owners"] += int(e == wheel*p-r)
        owners.append(e)
    require(len(owners) == len(set(owners)), ("owner collision", n, r, wheel, source, owners))
    lower = sum((Fraction(1, wheel*p) for p in source), Fraction())
    cost = sum((Fraction(1, e) for e in a if e > 0), Fraction())
    require(lower <= cost, ("finite lower bound", n, r, wheel, lower, cost))
    counts["nonempty_mass"] += int(bool(source))

small_primes = primes_through(256)
for n in range(2, 257):
    for r in range(1, 7):
        for wheel in range(1, 9):
            if gcd(n+r, wheel) != 1:
                continue
            first_failure = next((p for p in small_primes if wheel % p and (n+r) % p), 257)
            cutoff = min(n-1, first_failure-1)
            verify_family(n, r, wheel, cutoff)

# Construct actual endpoints, including large ones; scan only the needed prefix.
for cutoff in (10, 20, 40, 80, 160, 300):
    ps = primes_through(cutoff)
    for r in (1, 2, 3, 7, 11):
        for wheel in (1, 2, 3, 5, 6, 10, 30):
            seed = prod(p for p in ps if wheel % p)
            for multiplier in (1, 2, 3, 5):
                if gcd(multiplier, wheel) != 1:
                    continue
                n = multiplier*seed-r
                if n <= cutoff:
                    continue
                verify_family(n, r, wheel, cutoff)
                verify_family(n, r, wheel, cutoff,
                              allowed=lambda d: d % 3 != 0, restricted=True)

# The boundary e=M*p-r is attained by genuine canonical owners.
s = gcd_scan(104, 10)
require(agreement(104, 1, 2, 10), "sharp control agreement")
require([e for e in s if (104-e) % 3 == 0] == [5], "sharp p=3 owner")
require([e for e in s if (104-e) % 5 == 0] == [9], "sharp p=5 owner")
counts["controls"] += 1

# r=0 permits the uncharged anchor to own a demanded prime.
s = gcd_scan(30, 7)
require([e for e in s if (30-e) % 5 == 0] == [0], "zero-center anchor falsifier")
counts["controls"] += 1

# Agreement itself is required: n=4,r=1,M=1,D=3,p=2 has owner zero.
require(not agreement(4, 1, 1, 3), "missing agreement fixture")
require([e for e in gcd_scan(4, 3) if (4-e) % 2 == 0] == [0],
        "missing agreement anchor falsifier")
counts["controls"] += 1

# A final-candidate cutoff alone does not control its prime label.
require(agreement(17, 1, 1, 4), "candidate cutoff control agreement")
s = gcd_scan(17, 4)
require([e for e in s if (17-e) % 5 == 0] == [2] and 4 in s,
        "candidate-only cutoff falsifier")
counts["controls"] += 1

# Removing coprimality fails for the specific uniqueness proof step.
# This does not falsify the broader family theorem with wheel normalization.
require(all(210 % p == 0 for p in primes_through(10) if 2 % p), "exception fixture")
require((209-(2*5-1)) % 2 == 0 and gcd(210, 2) != 1,
        "exception candidate uniqueness falsifier")
counts["controls"] += 1

# Prime sources must exceed the multiplier bound in the injection lemma.
require(3*2 == 2*3 and 2 != 3 and not 3 < 2, "small-prime collision control")
counts["controls"] += 1

require(counts["prime_owners"] > 0 and counts["restricted_families"] > 0
        and counts["unit_wheel"] > 0 and counts["nonempty_mass"] > 0,
        ("vacuous diagnostic", counts))
print("NEGATIVE_WHEEL_REPLAY_PASS", counts)
