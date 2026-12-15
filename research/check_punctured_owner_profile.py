#!/usr/bin/env python3
"""Independent actual-history controls for punctured owner profiles."""
from collections import defaultdict
from functools import lru_cache
from itertools import combinations
from math import gcd, prod
import json


def require(ok, *context):
    if not ok:
        raise AssertionError(context)


@lru_cache(None)
def factors(m):
    out, p = [], 2
    while p * p <= m:
        if m % p == 0:
            out.append(p)
            while m % p == 0:
                m //= p
        p += 1
    if m > 1:
        out.append(m)
    return tuple(out)


@lru_cache(None)
def history(n):
    require(n >= 2, "endpoint", n)
    direct = [0]
    for d in range(1, n):
        if all(gcd(n - d, n - b) == 1 for b in direct):
            direct.append(d)
    events, owner = [], {}
    for d in range(n):
        fs = factors(n - d)
        if all(q not in owner for q in fs):
            events.append(d)
            for q in fs:
                owner[q] = d
    require(direct == events, "independent scans", n)
    require(direct[0] == 0 and direct[-1] == n - 1, "strict units", n)
    return tuple(direct), owner


def determinant(n, b, p, r, h):
    return p * r * h + r * (n % p) - p * (n % r) - b * (r - p)


def legal_slots(n, b, p, q, J, owner):
    out = []
    for i in range(min(J, n // p)):
        d, c = n % p + i * p, n // p - i
        if b < d < owner.get(p, n) and c % q == 0:
            require(0 < c and d < n and n - d == p * c,
                    "strict row", n, b, p, q, i)
            require((n - b) % q == 0 and (d - b) % q == 0,
                    "actual owner incidence", n, b, p, q, i)
            out.append(i)
    return out


stats = dict(endpoints=0, families=0, classes=0, rows=0,
             multilabel=0, unequal=0, overlaps=0, improved=0)


def check_case(n, b, p, r, J):
    selected, owner = history(n)
    require(b in selected and p < r and factors(p) == (p,)
            and factors(r) == (r,) and J >= 0, "hypotheses")
    classes, rows = defaultdict(set), []
    for q in factors(n - b):
        require(owner[q] == b, "actual acquisition", n, b, q)
        ii = legal_slots(n, b, p, q, J, owner)
        jj = legal_slots(n, b, r, q, J, owner)
        for i in ii:
            for j in jj:
                h = i - j
                classes[h].add(q)
                rows.append((q, i, j))
    if not classes:
        return classes, rows
    require(b < owner.get(p, n), "late target", n, b, p)
    M, active_product = J * p * r, 1
    labels = set().union(*classes.values())
    Q = prod(labels)
    require(len(classes) <= 2 * J - 1, "shift inventory")
    for h, qs in classes.items():
        D, Qh = determinant(n, b, p, r, h), prod(qs)
        require(0 < abs(D) < M, "chronological determinant", n, b, p, r, J, h)
        require(D % Qh == 0 and (n - b) % Qh == 0,
                "class divisibility", n, b, p, r, J, h, qs)
        require(Qh <= abs(D) < M, "fixed-shift product")
        active_product *= abs(D)
    require(active_product % Q == 0 and (n - b) % Q == 0,
            "union divisibility", n, b, p, r, J)
    require(Q <= active_product < M ** len(classes), "sparse class envelope")
    stats["families"] += 1
    stats["classes"] += len(classes)
    stats["rows"] += len(rows)
    stats["multilabel"] += len(labels) > 1
    stats["unequal"] += any(h != 0 for h in classes)
    stats["overlaps"] += sum(map(len, classes.values())) > len(labels)
    stats["improved"] += active_product < n - b
    return classes, rows


for n in range(2, 301):
    selected, owner = history(n)
    stats["endpoints"] += 1
    ps = [p for p in range(2, min(n, 31) + 1) if factors(p) == (p,)]
    for at, p in enumerate(ps):
        for r in ps[at + 1:]:
            for b in selected:
                if b >= min(owner.get(p, n), owner.get(r, n)):
                    continue
                for J in range(1, 5):
                    check_case(n, b, p, r, J)


classes, rows = check_case(2311, 1, 13, 17, 4)
require(classes == {0: {2, 3, 7}, -2: {2, 11}, 2: {2, 5},
                    -3: {3}, 3: {3}}, "2311 full class inventory", classes)
require(history(2311)[1][13] == 62 and history(2311)[1][17] == 84,
        "2311 actual deadlines")
require(prod(set().union(*classes.values())) == 2310 > 4 * 13 * 17,
        "unpartitioned Jpr bound must fail")
require(prod(q for q, i, j in rows if i == j) == 252 > 42,
        "repeated incidence is not a new prime factor")
classes43, _ = check_case(43, 1, 5, 11, 3)
require(classes43 == {-1: {2}, 1: {2}, 2: {3}}, "43 unequal profiles")
require(prod(prod(qs) for qs in classes43.values()) == 12
        and 42 % 12 != 0, "different classes may share one label")

# Dropping target lateness admits a zero determinant on actual rows.
require(history(43)[1][2] == history(43)[1][3] == history(43)[1][7] == 1,
        "late-target control ownership")
require(1 < 43 % 2 + 7 * 2 < 43 and 1 < 43 % 3 + 7 * 3 < 43
        and (43 // 2 - 7) % 7 == (43 // 3 - 7) % 7 == 0
        and determinant(43, 1, 2, 3, 0) == 0, "late-target falsifier")
require(determinant(43, 1, 5, 5, 0) == 0, "distinct targets are required")

# The first excluded slot gives mark zero; it is not a strict candidate.
k = 43 // 5
require(43 % 5 + k * 5 == 43 and 43 // 5 - k == 0 and 0 % 7 == 0,
        "zero cofactor cutoff")
require(43 % 5 + (k - 1) * 5 == 38 and 43 // 5 - (k - 1) == 1,
        "last strict slot")
require(check_case(43, 1, 5, 11, 0) == ({}, []), "empty slot window")


def puncture_fixture(qs, p, r, J, t, expected_threshold):
    """Actual finite prefix, not a full scan or a bounded-full-cost claim.

    The theorem needs owner 1 before every row and before target acquisition.
    It does NOT require every row to precede target acquisition.
    """
    Q, M = prod(qs), J * p * r
    n = Q + 1
    require(all(factors(q) == (q,) for q in qs), "puncture prime inventory")
    require(n % p and n % r and Q % p and Q % r,
            "targets not acquired at anchor or owner 1", n, p, r)
    profile = [(q, (n // p) % q, (n // r) % q) for q in qs]
    limit = max(max(n % p + i * p, n % r + j * r) for q, i, j in profile)
    selected = [0]
    for d in range(1, limit + 1):
        if all(gcd(n - d, n - a) == 1 for a in selected):
            selected.append(d)
    require(selected[1] == 1, "puncture actual first positive owner")
    for q, i, j in profile:
        require(next(a for a in selected if (n - a) % q == 0) == 1,
                "puncture actual acquisition", n, q)
        dp, dr, cp, cr = n % p + i * p, n % r + j * r, n // p - i, n // r - j
        require(i < J and j < J and 1 < dp < n and 1 < dr < n,
                "puncture strict chronological rows", n, q)
        require(cp > 0 and cr > 0 and cp % q == cr % q == 0
                and n - dp == p * cp and n - dr == r * cr,
                "puncture cofactor identities", n, q)
    require(M ** (t + 1) == expected_threshold < Q,
            "nonvacuous puncture power", n, t)
    count = 0
    for drop in combinations(qs, t):
        keep = [(q, i, j) for q, i, j in profile if q not in drop]
        u, v = min(i for q, i, j in keep), min(j for q, i, j in keep)
        require(any(i - u != j - v for q, i, j in keep),
                "punctured normalized profiles", n, drop, u, v)
        count += 1
    # Dropping the lower bounds on normalization permits all Nat differences zero.
    require(all(max(i - J, 0) == max(j - J, 0) == 0 for q, i, j in profile),
            "normalization lower bounds are substantive")
    return dict(endpoint=n, prefix=limit, selected=len(selected), removed=t, checked=count)


puncture_one = puncture_fixture([2, 3, 5, 7, 11, 13, 17, 19, 23, 29],
                               31, 37, 30, 1, 1184048100)
puncture_two = puncture_fixture([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43],
                               47, 53, 44, 2, 1316676887180864)
require(puncture_one["checked"] == 10 and puncture_two["checked"] == 91,
        "complete deletion inventories")
print(json.dumps(dict(status="PASS", controls=12, punctures=[puncture_one, puncture_two],
                     **stats), sort_keys=True))
