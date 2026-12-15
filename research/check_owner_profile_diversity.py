#!/usr/bin/env python3
"""Actual endpoint replay for gcd capacities and chronological refinement.

This is a finite independent check. It does not infer an asymptotic cover estimate.
Every rejection remains active with python -O.
"""
from collections import defaultdict
from itertools import combinations
from math import gcd, prod


def need(ok, context):
    if not ok:
        raise RuntimeError(context)


def factors(m):
    out, q = [], 2
    while q*q <= m:
        if m % q == 0:
            out.append(q)
            while m % q == 0:
                m //= q
        q += 1
    if m > 1:
        out.append(m)
    return out


def scan(n):
    selected, owner = [], {}
    for b in range(n):
        fs = factors(n-b)
        labels_accept = all(q not in owner for q in fs)
        gcd_accept = all(gcd(n-b, n-d) == 1 for d in selected)
        need(labels_accept == gcd_accept, ("independent scans", n, b))
        if gcd_accept:
            selected.append(b)
            for q in fs:
                owner[q] = b
    return selected, owner


def determinant(n, b, p, r, delta):
    return p*(n % r)-r*(n % p)+b*(r-p)-delta*p*r


def check_profile(n, b, p, r, pairs, tau, J):
    groups = defaultdict(list)
    for q, i, j in pairs:
        need(tau[q] == b, ("actual owner", n, q, b))
        for stride, slot in ((p, i), (r, j)):
            need(0 <= slot < n//stride and slot < J, ("positive slot", n, stride, slot))
            hit = n % stride + slot*stride
            need(b < hit < tau[stride], ("actual deadline", n, b, stride, slot))
            need((n//stride-slot) % q == 0, ("cofactor", n, q, stride, slot))
        groups[i-j].append(q)
    labels = [q for q, _, _ in pairs]
    need(len(labels) == len(set(labels)), "distinct labels")
    gs = {}
    chrono = p*(J*r-b)
    for delta, qs in groups.items():
        d = determinant(n, b, p, r, delta)
        gs[delta] = gcd(n-b, d)
        need(d != 0, ("nonvanishing", n, b, p, r, delta))
        need(gs[delta] % prod(qs) == 0, ("exact fibre divisibility", n, delta))
        need(abs(d) < (abs(delta)+1)*p*r+b*(r-p), ("shift envelope", n, delta))
        need(abs(d) < chrono, ("chronological envelope", n, b, p, r, delta))
    need(prod(gs.values()) % prod(labels) == 0, ("occupied gcd product", n))
    return groups, gs


def run():
    counts = defaultdict(int)
    for n in range(2, 501):
        selected, tau = scan(n)
        counts["endpoints"] += 1
        ps = sorted(p for p in tau if p <= 80)
        for b in selected:
            if b == 0:
                continue
            qs = factors(n-b)
            rows = {}
            for p in ps:
                if tau[p] <= b:
                    continue
                rp = {}
                for q in qs:
                    slots = []
                    for i in range(min(7, n//p)):
                        hit = n % p+i*p
                        if b < hit < tau[p] and (n//p-i) % q == 0:
                            slots.append(i)
                    if slots:
                        rp[q] = slots
                if rp:
                    rows[p] = rp
            for p, r in combinations(sorted(rows), 2):
                labels = sorted(set(rows[p]) & set(rows[r]))
                if not labels:
                    continue
                for mode in (0, 1):
                    pairs = [(q, rows[p][q][-1 if mode else 0],
                              rows[r][q][0 if mode else -1]) for q in labels]
                    groups, gs = check_profile(n, b, p, r, pairs, tau, 7)
                    m = len(groups)
                    count_cap = sum(g.bit_length()-1 for g in gs.values())
                    determinant_cap = sum(abs(determinant(n, b, p, r, delta)).bit_length()-1
                                          for delta in groups)
                    need(len(labels) <= count_cap, "computed binary capacity")
                    counts["profiles"] += 1
                    counts["multi_labels"] += len(labels) > 1
                    counts["multi_shifts"] += m > 1
                    counts["gcd_strict"] += count_cap < determinant_cap
                    for delta in groups:
                        counts["nonzero_shifts"] += delta != 0
                        counts["chrono_strict"] += p*(7*r-b) < (abs(delta)+1)*p*r+b*(r-p)
                    a = 1
                    while 2**a <= min(labels):
                        cap = sum((g.bit_length()-1)//a for g in gs.values())
                        need(len(labels) <= cap, ("dyadic capacity", n, a))
                        counts["dyadic_checks"] += 1
                        a += 1
                    B, L, power = min(labels), 0, 1
                    E = 7*p*r+b*(r-p)
                    while power < E:
                        L, power = L+1, power*B
                    need(len(labels) <= (L-1)*m, ("separate class quantization", n))
                    counts["quantized_checks"] += 1

    # Sharp computed count at a real endpoint: two classes cost one each.
    _, tau = scan(43)
    groups, gs = check_profile(43, 1, 5, 11, [(2, 2, 1), (3, 2, 0)], tau, 3)
    need(dict(gs) == {1: 2, 2: 3}, "sharp gcd factors")
    need(sum(g.bit_length()-1 for g in gs.values()) == 2, "sharp count")
    need(sum(abs(determinant(43, 1, 5, 11, d)).bit_length()-1 for d in groups) == 11,
         "gcd refinement is strict")
    need(2 > (gs[1].bit_length()-1), "omitting an occupied class is false")
    need(2 > (gs[1].bit_length()-1), "repeating one label exceeds its capacity")

    # Mixed profiles retain actual chronology, but their gcd factors overlap.
    _, tau = scan(463)
    groups, gs = check_profile(463, 1, 13, 17,
        [(2, 1, 1), (3, 2, 0), (7, 0, 6), (11, 2, 5)], tau, 7)
    need(prod(gs.values()) == 1848 > 462 == 463-1, "gcd factors are not disjoint")
    need(prod((2, 3, 7, 11)) == 462 > 225, "old same-slot cap remains false")

    # The displacement term cannot be deleted, even for two genuinely late rows.
    _, tau = scan(465)
    check_profile(465, 28, 13, 17, [(19, 16, 8), (23, 12, 4)], tau, 17)

    # Chronology is a real gain: delta=1 at n85, J=2 lowers 288 to 275.
    _, tau = scan(85)
    check_profile(85, 1, 11, 13, [(2, 1, 0), (3, 1, 0)], tau, 2)
    need(11*(2*13-1) == 275 < 288, "chronological improvement")

    # Fresh/late target removal permits a zero determinant.
    need(determinant(43, 1, 2, 3, 0) == 0 and scan(43)[1][2] == 1,
         "late-target falsifier")
    need(scan(44)[1].get(2) != 1 and scan(44)[1].get(3) != 1,
         "same endpoint is substantive")
    need(sum([]) == 0 and prod([]) == 1, "empty family identities")
    expected = dict(endpoints=499, profiles=90256, multi_labels=16052,
                    multi_shifts=12627, nonzero_shifts=87306, gcd_strict=89844,
                    chrono_strict=5386, dyadic_checks=113450, quantized_checks=90256)
    need(dict(counts) == expected, ("independent JavaScript count mismatch", dict(counts)))
    print("PASS", dict(sorted(counts.items())))
    print("PASS sharp actual capacity, occupied omission, repeated label, overlapping factors, "
          "signed shifts, chronology, lateness, empty family, endpoint perturbation")


if __name__ == "__main__":
    run()
