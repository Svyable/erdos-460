#!/usr/bin/env python3
"""Independent exact controls for Lemma L (single-rail accumulation).

Positive: every single-rail rung set in a dyadic shell (brute force over
subsets at small scales, maximal AP fibers at larger scales) satisfies
card <= X//p + 1 and weight <= 1/p + 1/X, exact Fractions.

Falsifier: the AP family K^2 + 2j (j < K) on rail 2 has card = K and
weight <= 1, so card / (1 + weight) is unbounded -- no universal C
prices raw count by reciprocal weight. Dropping distinctness (repeated
rungs) or the shell (AP across many shells) breaks the repaired bound,
so both hypotheses are load-bearing.

Boundary: empty set, singleton, p > X (at most one rung), X = 1,
owner-price ratio K/b < 1/2 with b = 2K + 2.

Guards are explicit raises so the script is meaningful under python3 -O.
"""
from fractions import Fraction
from itertools import combinations


def check(cond, msg):
    if not cond:
        raise SystemExit(f"FAIL: {msg}")


def weight(R):
    return sum((Fraction(1, a) for a in R), Fraction(0))


def main():
    subsets = 0
    fibers = 0
    # Brute force: all subsets of each single-rail fiber, small shells.
    for X in range(1, 25):
        for p in (2, 3, 5, 7, 11, 13):
            for n in range(2 * X + 1, 2 * X + 2 * p + 1):
                fiber = [a for a in range(X, 2 * X) if (n - a) % p == 0]
                fibers += 1
                for r in range(len(fiber) + 1):
                    for R in combinations(fiber, r):
                        subsets += 1
                        check(len(R) <= X // p + 1,
                              f"card X={X} p={p} n={n} R={R}")
                        check(weight(R) <= Fraction(1, p) + Fraction(1, X),
                              f"weight X={X} p={p} n={n} R={R}")
                        check(weight(R) <= 1 + Fraction(1, p),
                              f"C=1 form X={X} p={p} R={R}")
    # Maximal fibers at larger scales (full AP in shell is extremal).
    for X in (100, 999, 1000, 4096, 10000):
        for p in (2, 3, 5, 97, 1009):
            n = 2 * X + p  # endpoint above shell, fixed residue
            R = [a for a in range(X, 2 * X) if (n - a) % p == 0]
            check(len(R) <= X // p + 1, f"maxfiber card X={X} p={p}")
            check(weight(R) <= Fraction(1, p) + Fraction(1, X),
                  f"maxfiber weight X={X} p={p}")
            if p > X:
                check(len(R) <= 1, f"p>X boundary X={X} p={p}")

    # Falsifier family: AP on rail 2 in shell [K^2, 2K^2).
    ratios = []
    for K in (3, 4, 5, 10, 50, 200, 1000):
        R = [K * K + 2 * j for j in range(K)]
        n = K * K + 2 * K
        check(all(K * K <= a < 2 * K * K and a < n and (n - a) % 2 == 0
                  for a in R), f"AP rail/shell K={K}")
        check(len(set(R)) == K, f"AP distinct K={K}")
        w = weight(R)
        check(w <= 1, f"AP weight<=1 K={K} w={float(w)}")
        check(w <= Fraction(1, K), f"AP weight<=1/K K={K}")
        ratios.append(Fraction(K, 1) / (1 + w))
    check(all(ratios[i] < ratios[i + 1] for i in range(len(ratios) - 1)),
          "AP ratio card/(1+weight) strictly grows")
    # Any proposed C is beaten: C = 10 needs K > 20, take K = 100.
    K = 100
    R = [K * K + 2 * j for j in range(K)]
    check(Fraction(K, 1) > 10 * (1 + weight(R)), "C=10 falsified")

    # Load-bearing hypotheses.
    # Distinctness dropped: repeated rung breaks card bound.
    X, p = 10, 3
    Rrep = [10] * 10
    check(len(Rrep) > X // p + 1, "repeated-rung falsifier")
    # Shell dropped: AP across shells has weight > 1/p + 1/X eventually
    # (harmonic growth on rail 2), e.g. even a in [10, 100000).
    Rlong = list(range(10, 100000, 2))
    check(weight(Rlong) > Fraction(1, 2) + Fraction(1, 10),
          "no-shell falsifier")

    # Boundary controls.
    check(weight([]) == 0, "empty weight")
    check(weight([7]) == Fraction(1, 7), "singleton weight")
    check(1 // 2 + 1 == 1, "X=1 card bound is 1")
    # Owner-price wall: K * (1/b) < 1/2 for b = 2K+2, rail 2, n = b+2.
    for K in (0, 1, 2, 10, 1000):
        b, n = 2 * K + 2, 2 * K + 4
        check(b < n and (n - b) % 2 == 0, f"owner rail K={K}")
        check(Fraction(K, b) < Fraction(1, 2), f"owner ratio K={K}")

    print(f"PASS: {subsets} subsets / {fibers} fibers, AP falsifier "
          f"ratio up to {float(ratios[-1]):.1f}, load-bearing + "
          f"boundary controls")


if __name__ == "__main__":
    main()
