#!/usr/bin/env python3
"""Independent finite replay for NovelCore.lean (Erdos 460 CRT mask).

For every odd prime q <= 23 and every mask T on the window primes
p in [q, 2q) with q not in T: build n by CRT (residue 0 at primes
< q; successor-difference or 1 at window primes), lift n above 2q,
then verify by direct greedy scan that
  * selection through 2q is exactly {1} u window primes,
  * window prime p is proper iff p in T (rough iff not),
  * window weight is identical for all masks at fixed q.
Controls: falsifier (wrong residues must NOT realize all-proper),
boundary (q=3 minimal, offset 2q composite unselected, a=n cutoff,
q=2 rejected).  Explicit raises only: safe under `python3 -O`.
"""
from fractions import Fraction
from math import gcd


def check(cond, msg):
    if not cond:
        raise AssertionError(msg)


def primes_below(n):
    return [p for p in range(2, n)
            if all(p % d for d in range(2, int(p ** 0.5) + 1))]


def is_prime(p):
    return p >= 2 and all(p % d for d in range(2, int(p ** 0.5) + 1))


def crt(pairs):
    """pairs: list of (residue, modulus), moduli pairwise coprime."""
    x, m = 0, 1
    for r, mod in pairs:
        # solve x + m*t = r (mod mod)
        inv = pow(m, -1, mod)
        t = ((r - x) * inv) % mod
        x += m * t
        m *= mod
        x %= m
    return x, m


def greedy(n, limit=None):
    # selection through `limit` depends only on earlier offsets;
    # CRT representatives n can be enormous, so never scan to n
    if limit is None:
        limit = n - 1
    sel = []
    for a in range(1, min(limit, n - 1) + 1):
        if gcd(n - a, n) == 1 and all(gcd(n - a, n - b) == 1 for b in sel):
            sel.append(a)
    return sel


def is_proper(n, a):
    m = n - a
    return any(m % p == 0 for p in primes_below(a + 1))


def mask_n(q, mask, residue_override=None):
    """mask: set of window primes prescribed proper (q not in mask)."""
    check(is_prime(q) and q > 2, f"q must be odd prime, got {q}")
    window = [p for p in primes_below(2 * q) if p >= q]
    check(q not in mask, "q must not be prescribed proper")
    pairs = [(0, p) for p in primes_below(q)]
    for i, p in enumerate(window):
        if residue_override is not None:
            r = residue_override
        elif i + 1 < len(window) and window[i + 1] in mask:
            r = window[i + 1] - p
        else:
            r = 1
        check(0 < r < p, f"residue {r} not in (0,{p})")
        pairs.append((r, p))
    x, mod = crt(pairs)
    while x <= 2 * q:
        x += mod
    return x, window


def verify(q, mask):
    n, window = mask_n(q, mask)
    check(n % 2 == 0, "n even")
    check(all(n % p == 0 for p in primes_below(q)), "small primes divide n")
    check(n % q != 0, "q does not divide n (least omitted prime)")
    sel = greedy(n, limit=2 * q)
    check(sel == [1] + window,
          f"q={q} mask={sorted(mask)} n={n}: window selection {sel} "
          f"!= {[1] + window}")
    check(2 * q not in sel, "boundary: offset 2q (composite) unselected")
    for p in window:
        check(is_proper(n, p) == (p in mask),
              f"q={q} n={n} p={p}: proper={is_proper(n, p)} mask={p in mask}")
    weight = sum(Fraction(1, a) for a in sel)
    rough_weight = sum(Fraction(1, a) for a in sel
                       if a == 1 or not is_proper(n, a))
    return n, weight, rough_weight


def main():
    total = 0
    for q in [p for p in primes_below(24) if p > 2]:
        window = [p for p in primes_below(2 * q) if p >= q]
        rest = window[1:]
        weights = set()
        rough_weights = set()
        for bits in range(1 << len(rest)):
            mask = {rest[i] for i in range(len(rest)) if bits >> i & 1}
            _, w, rw = verify(q, mask)
            weights.add(w)
            rough_weights.add(rw)
            total += 1
        check(len(weights) == 1, f"q={q}: window weight depends on mask")
        # extremes: q itself is always rough, so rough weight ranges
        # 1 + 1/q (all-proper beyond q) .. full window weight (all-rough)
        w = weights.pop()
        check(min(rough_weights) == 1 + Fraction(1, q),
              f"q={q}: all-proper extreme missing")
        check(max(rough_weights) == w, f"q={q}: all-rough extreme missing")
        print(f"q={q:2d} window={window} masks={1 << len(rest):3d} "
              f"weight={w} rough-weight range "
              f"[{min(rough_weights)}, {max(rough_weights)}] OK")
    # falsifier: residue 1 everywhere must NOT realize all-proper (q>=5
    # has a window prime > q; at q=3 too: p=5)
    for q in (3, 5, 7):
        window = [p for p in primes_below(2 * q) if p >= q]
        n, _ = mask_n(q, set(window[1:]), residue_override=1)
        check(not all(is_proper(n, p) for p in window[1:]),
              f"falsifier failed at q={q}: residue-1 n={n} all-proper?!")
    # boundary controls
    n8, w8, _ = verify(3, {5})
    check(is_proper(n8, 5), "q=3 all-proper representative")
    n16, _, _ = verify(3, set())
    check(not is_proper(n16, 5), "q=3 all-rough representative")
    check(greedy(10) == [1, 3, 9], "cutoff/anchor control: B(10)={1,3,9}, 5 blocked")
    try:
        mask_n(2, set())
        raise SystemExit("q=2 must be rejected")
    except AssertionError:
        pass
    print(f"PASS: {total} masks verified, falsifier + boundary controls OK")


if __name__ == "__main__":
    main()
