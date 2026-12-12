"""Independent controls for the owner-charge conversion and falsifier.

Native: exact 19-primorial prefix, owner 31 rejecting 89 and 149.
Foreign: complete scans 12 <= n <= 2000 in both anchor conventions
(0 < a < n), plus the explicit unbounded falsifier family
n = 107534 + 645795150*s checked at s = 0, 1, 2 by direct gcd tests.
No asymptotic claim is made from the finite scans.
"""
from collections import defaultdict
from fractions import Fraction
from math import gcd, isqrt, prod


def need(pred, *ctx):
    if not pred:
        raise AssertionError(ctx)


def factors(m):
    out, d = [], 2
    while d * d <= m:
        if m % d == 0:
            out.append(d)
            while m % d == 0:
                m //= d
        d += 1 if d == 2 else 2
    if m > 1:
        out.append(m)
    return out


def quarter(n, a):
    return all(4 * q > a for q in factors(n - a))


def greedy(n, anchor, stop):
    """Selected offsets a <= stop, by the prime-owner ledger."""
    used = {p: 0 for p in factors(n)} if anchor else {}
    sel = set()
    for a in range(1, stop + 1):
        fp = factors(n - a)
        if all(p not in used for p in fp):
            sel.add(a)
            used.update((p, a) for p in fp)
    return sel


def greedy_gcd(n, anchor, stop):
    """Selected offsets a <= stop, by direct pairwise gcd (independent)."""
    active = [0] if anchor else []
    sel = set()
    for a in range(1, stop + 1):
        if all(gcd(n - a, n - b) == 1 for b in active):
            sel.add(a)
            active.append(a)
    return sel


# --- Native control: 19-primorial, owner 31, rows 89 and 149. ---
n19 = prod([2, 3, 5, 7, 11, 13, 17, 19])
sel = greedy(n19, True, isqrt(n19 - 1))
need(31 in sel and 89 not in sel and 149 not in sel, "native rows")
need(quarter(n19, 89) and quarter(n19, 149), "native quarter")
need((n19 - 31) % (29 * 59) == 0, "native product divides n-b")
need(149 - 89 >= 12, "native spacing")
native_ratio = 31 * (Fraction(1, 89) + Fraction(1, 149))
need(native_ratio < 1, "native ratio below one", native_ratio)
print("native 19-primorial owner 31 rows 89,149 ratio", native_ratio,
      float(native_ratio))

# --- Foreign complete scans: every n in [12, 2000], both anchors. ---
# Verify classification, distinct-witness product, spacing, and the
# card/L charge bound for every owner fibre of rejected quarter rows.
max_ratio = Fraction(0)
max_case = None
total_q = total_rej = 0
for anchor in (True, False):
    for n in range(12, 2001):
        used = {p: 0 for p in factors(n)} if anchor else {}
        fibres = defaultdict(list)
        for a in range(1, n):
            fp = factors(n - a)
            blockers = [(used[p], p) for p in fp if p in used]
            if a >= 8 and all(4 * p > a for p in fp):
                total_q += 1
                if blockers:
                    total_rej += 1
                    for b, p in blockers:
                        # Quarter rejection is odd-gap or reserve only.
                        need(a - b in (p, 2 * p, 3 * p), n, a, b, p)
                        if a - b == 2 * p and b > 0:
                            fibres[b].append((a, p))
            if not blockers:
                used.update((p, a) for p in fp)
        for b, rows in fibres.items():
            ps = [p for _, p in rows]
            need(len(set(ps)) == len(ps), "distinct witnesses", n, b, rows)
            need((n - b) % prod(ps) == 0, "product divides", n, b, rows)
            need(all(b < 2 * p for p in ps), "quarter band", n, b, rows)
            L = min(a for a, _ in rows)
            charge = sum(Fraction(1, a) for a, _ in rows)
            need(charge <= Fraction(len(rows), L), "card/L", n, b, rows)
            need(L ** len(rows) <= 4 ** len(rows) * (n - b),
                 "pow card", n, b, rows)
            if n % 3 == 0 and b % 3 != 0:
                aa = sorted(a for a, _ in rows)
                need(all(y - x >= 12 for x, y in zip(aa, aa[1:])),
                     "12 spacing", n, b, rows)
            ratio = b * charge
            if ratio > max_ratio:
                max_ratio, max_case = ratio, (n, anchor, b, tuple(rows))
print("complete scans n<=2000 both anchors: quarter", total_q,
      "rejected", total_rej, "max owner ratio", max_ratio,
      float(max_ratio), "at", max_case)
need(max_ratio < 1, "small complete range stays below one")

# Ledger vs direct gcd agreement on a foreign sample (odd/even,
# primorial and non-primorial), complete 0 < a < n.
for n in (97, 210, 944, 1157, 2000):
    for anchor in (True, False):
        need(greedy(n, anchor, n - 1) == greedy_gcd(n, anchor, n - 1),
             "gcd agreement", n, anchor)
print("ledger/gcd agreement complete for n in 97,210,944,1157,2000")

# --- Falsifier family: same n, both anchors, unbounded in s. ---
rows = [(19, 5), (31, 11), (43, 17), (55, 23)]
ratio = 9 * sum(Fraction(1, a) for a, _ in rows)
need(ratio == Fraction(1583748, 1392985) and ratio > 1, "ratio", ratio)
for s in range(3):
    n = 107534 + 645795150 * s
    need(n - 9 == 21505 * (5 + 30030 * s), "family form", s)
    need((n - 9) % prod([5, 11, 17, 23]) == 0, "family product", s)
    for anchor in (True, False):
        sel = greedy_gcd(n, anchor, 55)
        need(9 in sel, "owner selected", s, anchor)
        need(all(a not in sel for a, _ in rows), "rows rejected", s, anchor)
    for a, p in rows:
        # Quarter by the exact small-prime test, independent of factoring.
        small = [q for q in range(2, a // 4 + 1)
                 if all(q % d for d in range(2, q))]
        need(all((n - a) % q for q in small), "family quarter", s, a)
        need(gcd(n - a, n - 9) == p, "family witness", s, a, p)
        need(a ** 3 < 64 * n, "below cubic cutoff", s, a)
    print("falsifier s", s, "n", n, "both anchors owner 9 rows",
          [a for a, _ in rows], "ratio", ratio, float(ratio))

# Boundary controls: strict quarter threshold and reserve shapes.
need(quarter(19, 10) and 10 < 12 and 3 in factors(19 - 10),
     "a=10, p=3 below 12-threshold")
need(quarter(107534, 19) and 4 * 5 > 19, "strict 4p>a boundary")
print("all owner-charge controls passed")
