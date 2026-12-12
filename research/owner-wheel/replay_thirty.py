#!/usr/bin/env python3
"""Independent integer replay of the 30-wheel and its sharpness example.

No assumptions from Lean are used; gcd vs prime-owner selected histories are
compared at each step. Deliberately uses exceptions rather than assert so
python -O cannot erase checks.
"""
from bisect import bisect_right
from collections import defaultdict
from functools import lru_cache
from math import gcd


def need(test, msg):
    if not test:
        raise RuntimeError(msg)


@lru_cache(None)
def factors(k):
    out = []
    d = 2
    while d * d <= k:
        if k % d == 0:
            out.append(d)
            while k % d == 0:
                k //= d
        d += 1 if d == 2 else 2
    if k > 1:
        out.append(k)
    return tuple(out)


def run(n, stop, check_gcd=True):
    selected = [0]
    owners = dict.fromkeys(factors(n), 0)
    fibres = defaultdict(list)
    checked = 0
    for a in range(1, min(n, stop + 1)):
        fp = factors(n - a)
        take = all(p not in owners for p in fp)
        if check_gcd:
            direct = all(gcd(n - a, n - b) == 1 for b in selected)
            need(take == direct, ("greedy disagreement", n, a))
        if 30 <= n and n % 30 == 0 and a >= 20 and all(4 * p > a for p in fp):
            if not take:
                # Owners in this quarter-rough band are forced to be of the form
                # b=a-2p; their prime labels can be checked without a greedy guess.
                for p in fp:
                    b = a - 2 * p
                    if b > 0 and owners.get(p) == b:
                        need(b in selected and b % 30 in (1, 7, 11, 13, 17, 19, 23, 29),
                             ("bad owner", n, a, b, p))
                        need(p % 2 and p % 3 and p % 5 and
                             (b + 2 * p) % 3 and (b + 2 * p) % 5,
                             ("bad wheel class", n, a, b, p))
                        fibres[b].append((a, p))
                        checked += 1
        if take:
            selected.append(a)
            for p in fp:
                owners[p] = a
    for b, rows in fibres.items():
        vals = sorted(set(a for a, _ in rows))
        for idx, x in enumerate(vals):
            need(bisect_right(vals, x + 59) - idx <= 3,
                 ("three-in-sixty cap failed", n, b, x, vals))
            need(bisect_right(vals, x + 119) - idx <= 6,
                 ("six-in-120 cap failed", n, b, x, vals))
    return selected, fibres, checked


def main():
    trials = total = 0
    for n in range(30, 2401, 30):
        selected, fibres, checked = run(n, min(n - 1, 450))
        trials += 1
        total += checked
    n = 51360
    selected, fibres, checked = run(n, 60)
    need(1 in selected and not any(a in selected for a in (23, 47, 59)),
         "the three examples must be actually rejected")
    need(fibres[1] == [(23, 11), (47, 23), (59, 29)],
         ("sharpness must be exact", fibres[1]))
    need(n - 1 == 7 * 11 * 23 * 29, "factorisation witness")
    print(f"{trials} anchored endpoints, {total} quarter-rough owner incidences checked")
    print(f"sharp n={n}, owner 1, real rejections: {fibres[1]}")


if __name__ == "__main__":
    main()
