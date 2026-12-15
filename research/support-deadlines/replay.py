#!/usr/bin/env python3
"""Independent exact replay of support deadlines in genuine anchored scans.
All checks use explicit exceptions, so python -O retains verification.
This is a finite audit, not asymptotic evidence or a resolution of #460.
"""
from math import gcd
import argparse


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def factor_table(limit):
    out = [() for _ in range(limit + 1)]
    for m in range(2, limit + 1):
        k, p, fs = m, 2, []
        while p * p <= k:
            if k % p == 0:
                fs.append(p)
                while k % p == 0:
                    k //= p
            p += 1
        if k > 1:
            fs.append(k)
        out[m] = tuple(fs)
    return out


def actual_scans(n, factors):
    by_gcd = [0]
    for a in range(1, n):
        if all(gcd(n-a, n-b) == 1 for b in by_gcd):
            by_gcd.append(a)
    by_primes = [0]
    tau = {p: 0 for p in factors[n]}
    for a in range(1, n):
        if not any(p in tau for p in factors[n-a]):
            by_primes.append(a)
            for p in factors[n-a]:
                tau[p] = a
    require(by_gcd == by_primes, ("scan disagreement", n, by_gcd, by_primes))
    return by_gcd, tau


def run(limit):
    require(limit >= 56, "limit must include all exact controls, at least 56")
    factors = factor_table(limit)
    primes = [p for p in range(2, limit+1) if factors[p] == (p,)]
    expected = {
        4: [0,1,3],
        5: [0,1,2,4],
        8: [0,1,3,5,7],
        13: [0,1,2,6,8,12],
        14: [0,1,3,5,9,13],
        31: [0,1,2,8,12,14,18,20,24,30],
        33: [0,1,2,4,8,10,14,16,20,26,32],
        56: [0,1,3,5,9,13,15,19,25,27,33,37,43,55],
    }
    scans = {}
    period_cases = corridor_cases = improved_cases = support_cases = 0
    acquired_cases = acquired_improved = acquired_new = 0
    largest_run = (0, None)
    first_composite_failure = None

    for n in range(2, limit+1):
        selected, tau = actual_scans(n, factors)
        scans[n] = selected, tau
        require(all(p in tau for p in primes if p <= n), ("prime unowned", n))
        if n in expected:
            require(selected == expected[n], ("displayed history", n, selected))

        # General acquired-prime version, including multipliers containing
        # prime factors that were already acquired. These are actual blockers.
        for a in range(1, n):
            for q in factors[n-a]:
                if tau[q] >= a:
                    continue
                d = (n-a)//q
                R = 1
                while d+R <= n and any(tau[p] >= a for p in factors[d+R]):
                    R += 1
                acquired_cases += 1
                require(tau[q]+R*q <= a, ("known-owner corridor",n,a,d,q,R))
                if R > 1:
                    acquired_improved += 1
                    if not all(tau[p] >= a for p in factors[d]):
                        acquired_new += 1

        # Every selected mark is maximal for its own entire prime semigroup.
        for b in selected:
            support = set(factors[n-b])
            for m in range(1, n+1):
                if all(p in support for p in factors[m]):
                    support_cases += 1
                    require(m <= n-b, ("own-support maximum", n, b, m))
            # The genuine counterexample to deleting q's primality is minimal
            # among endpoints under the same positive, nonunit hypotheses.
            if first_composite_failure is None:
                for d in range(2, n//4+1):
                    if not all(p in support for p in factors[d]):
                        continue
                    for q in range(4, n//d+1):
                        if factors[q] == (q,):
                            continue
                        if n-b < d*q and n < (d+1)*q:
                            first_composite_failure = (n, b, d, q)
                            break
                    if first_composite_failure:
                        break

        # b need not itself be selected: the ledger theorem permits any
        # threshold. Check all thresholds for stronger independent coverage.
        # For fixed d the allowed thresholds are exactly b<=min(tau(p):p|d).
        # Enumerating this interval visits the same complete case inventory
        # without rescanning impossible multipliers for every threshold.
        for d in range(2, n//2+1):
            last_b = min(tau[p] for p in factors[d])
            if last_b == 0:
                continue
            for q in primes:
                if d*q > n:
                    break
                a = n-d*q
                for b in range(a+1, last_b+1):
                    period_cases += 1
                    require(tau[q]+q <= a, ("first period", n, b, d, q, tau[q]))
                    # Find the longest covered run before the next coefficient
                    # whose prime factors were all acquired before b.
                    R = 1
                    while d+R <= n and any(tau[p] >= b for p in factors[d+R]):
                        R += 1
                    require(d+R <= n, ("cofactor run exceeded endpoint", n,b,d,q))
                    corridor_cases += 1
                    require(tau[q]+R*q <= a,
                            ("amplified corridor", n,b,d,q,R,tau[q]))
                    if R > 1:
                        improved_cases += 1
                    if R > largest_run[0]:
                        largest_run = (R, (n,b,d,q,a,tau[q]))

    require(first_composite_failure == (14,5,3,4),
            ("least composite-cofactor failure", first_composite_failure))

    # Exact sharpness, boundary, and proper-support controls.
    require(scans[8][1][2]+2 == 8-3*2, "n8 period equality")
    require(scans[13][1][2] == 1 and scans[13][1][2]+2 == 13-5*2,
            "n13 positive-owner period equality")
    require(scans[56][1][2]+2 == 56-27*2, "n56 proper support equality")
    require(51 % 27 != 0 and set(factors[27]) <= set(factors[51]),
            "prime support is strictly weaker than divisibility")
    require(scans[8][1][7] == 8-1*7, "unit multiplier boundary")
    require(scans[4][1][2] == 0 and 0+2 > 0, "weak future anchor boundary")
    require(scans[5][1][2] == 1 and 1+2 > 1, "weak future positive boundary")
    tau33 = scans[33][1]
    tau13 = scans[13][1]
    require(tau13[2] == 1 and tau13[3] == 1 and tau13[5] == 8 and
            13 % 5 == 3 and ((13//5) % 2) == 0 and 1 < 2 < 5 and
            tau13[2]+2*2 > 3 and not any(tau13[p] >= 3 for p in factors[6]),
            "actual n13 Legal row falsifies a free second period")
    require(tau33[2] == 1 and tau33[5] == 8 and tau33[7] == 26,
            "n33 actual acquisitions")
    require(33 % 7 == 5 and ((33//7) % 2) == 0 and 1 < 2 < 7,
            "n33 actual Legal row p7,j0,q2,Z1,sep1")
    require(not all(tau33[p] >= 5 for p in factors[14]) and
            any(tau33[p] >= 5 for p in factors[15]) and tau33[2]+2*2 == 5,
            "n33 strict extension beyond all-future multiplier")
    for n,b,d,q,R in [(14,5,5,2,2), (31,8,13,2,2)]:
        selected, tau = scans[n]
        require(all(tau[p] >= b for p in factors[d]), ("R2 multiplier", n))
        require(all(any(tau[p] >= b for p in factors[d+j]) for j in range(1,R)),
                ("R2 cofactor corridor", n))
        require(tau[q]+R*q == n-d*q, ("R2 sharp equality", n))

    print(f"exact anchored histories: {limit-1}; two independent scans agree")
    print(f"own-support maximum cases: {support_cases}")
    print(f"first-period cases: {period_cases}; amplified corridor cases: {corridor_cases}")
    print(f"strict improvements R>1: {improved_cases}; largest R: {largest_run}")
    print(f"known-owner cases: {acquired_cases}; R>1: {acquired_improved}; "
          f"R>1 with initial all-future support false: {acquired_new}")
    print(f"least composite-cofactor failure: {first_composite_failure}")
    print("sharp controls n=8,13,14,31,33,56; weak-future boundaries n=4,5; unit boundary n=8")
    print("all exact checks passed; no asymptotic claim")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--limit", type=int, default=500)
    args = parser.parse_args()
    run(args.limit)

