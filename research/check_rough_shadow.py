"""Independent exact gcd replay for RoughShadowControl.lean.

This is a finite falsifier of an unqualified local transport. It is not a
bounded full-cost sequence or an asymptotic instance of PR170's parameters.
"""
from fractions import Fraction
from math import gcd


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def factors(value):
    result = []
    divisor = 2
    while divisor * divisor <= value:
        if value % divisor == 0:
            result.append(divisor)
            while value % divisor == 0:
                value //= divisor
        divisor += 1
    if value > 1:
        result.append(value)
    return result


def scan(n, anchored=True):
    selected = [0] if anchored else []
    for offset in range(1, n):
        if all(gcd(n-offset, n-earlier) == 1 for earlier in selected):
            selected.append(offset)
    owners = {}
    for offset in selected:
        for prime in factors(n-offset):
            require(prime not in owners, "two owners for a prime")
            owners[prime] = offset
    return selected, owners


def legal(n, z, ratio, owners, target, slot):
    cofactor = n // target - slot
    hit = n % target + slot * target
    return [q for q in factors(cofactor)
            if q != target and z < q and 0 < owners[q] < hit
            and ratio*q < target]


expected = [0, 1, 7, 11, 13, 17, 19, 23, 29, 37, 43, 47, 49, 53, 61,
            67, 77, 79, 83, 89, 91, 97, 103, 109, 119, 121, 127, 131,
            133, 137, 149, 161, 163, 167, 169, 179, 181, 187]
n, z, ratio, target, slot, blocker, b = 360, 5, 5, 47, 0, 7, 17
selected, owners = scan(n)
require([a for a in selected if a <= 192] == expected, "prefix mismatch")
require(owners[blocker] == b, "wrong first owner of 7")
require(owners[target] > 192, "target acquired before window ends")
require(n % target + slot*target == 31, "wrong forward hit")
require(n // target - slot == 7, "wrong cofactor")
require(all(q > z for q in factors(7)) and gcd(7, n) == 1,
        "cofactor is not rough and seed-free")
require(legal(n, z, ratio, owners, target, slot) == [7],
        "complete legal neighborhood is not the singleton 7")
require(31 not in selected, "forward row was accepted")
backward = [b-k*blocker for k in range(1, b//blocker+1)]
require(backward == [10, 3], "wrong complete backward hit list")
for offset in backward:
    require(gcd(n-offset, n) > 1, "backward hit is not seed-blocked")
    earlier_blockers = [q for q in factors(n-offset) if owners[q] < offset]
    require(earlier_blockers and all(owners[q] == 0 for q in earlier_blockers),
            "a backward hit has a positive earlier blocker")
    require(all(gcd(n-offset, n-a) == 1 for a in selected if 0 < a < offset),
            "positive selected blocker found directly by gcd")

# Boundary/perturbation controls: the anchor and the common endpoint matter.
unanchored, unanchored_owners = scan(n, anchored=False)
require(unanchored_owners[7] == 3, "unanchored control changed unexpectedly")
for perturbed in [359, 361]:
    _, perturbed_owners = scan(perturbed)
    require(perturbed_owners[7] != 17, "endpoint perturbation kept fake owner")

full_cost = sum((Fraction(1, a) for a in selected if a), Fraction(0))
print("ROUGH_SHADOW_EXIT=0")
print(f"n={n}; complete selected count={len(selected)}; prefix count={len(expected)}")
print(f"owner7={owners[7]}; owner47={owners[47]}; legal labels=[7]; legal owners=[17]")
print(f"backward hits={backward}; every earlier blocker is zero-owned")
print(f"full anchored cost={full_cost} (approximately {float(full_cost):.12f})")
