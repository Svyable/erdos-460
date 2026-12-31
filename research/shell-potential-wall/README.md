# Erdős #460 — shell-potential wall

**Verdict: EXACT WALL** (naive uniform shell lemma falsified in the anchor
range; restricted shell lemma above the anchor range is the flip).
Labels: **PURE** (finite Lean core) · **written** (backwards induction,
Mertens asymptotics, instantiation) · **computational** (exact-rational
checker) · **conditional** (restricted shell lemma, unproved) ·
**CLAIM** (candidate mechanism, prior-art unaudited).
Draft only; no merge, no Palomar, no upstream. Does **not** prove
divergence of `S(n)`, and does not revive capped-share/excess (PR #79).

## Backwards induction from the apex

Assume the apex `S(n) ≥ c·log log n − O(1)` for all large `n`, where
`S(n) = Σ 1/a` over anchored greedy offsets (`0` selected; `a = 1..n−1`
selected iff `gcd(n−a, n−b) = 1` for all previously selected `b`).
Beginner's shape: `log log n` is a harmonic sum over dyadic shells.
For `A = 2^k` define

- shell mass `s(A) = Σ_{selected A < a ≤ 2A} 1/a`;
- claimed-prime potential
  `u(A) = ∏_{p ≤ 2A, p claimed by offset ≤ 2A or p ∣ n} (1 − 1/p)`.

Blocker localization (PURE, `blocker_le_offset`): a prime blocking offset
`a` via an earlier selected `b < a` divides `a − b`, hence is `< a`; via
the anchor it divides `a`, hence is `≤ a`. So a dyadic shell only ever
sees primes `≤ 2A` — exactly the primes in `u(A)`. Heuristically the
selected density in the shell is `u(A)`, so `s(A) ≈ u(A)·ln 2`, and
intra-shell blocking (a prime first claimed inside the shell blocking
later shell offsets) is charged to the potential drop `u(A) − u(2A)`.
The naive uniform shell lemma would be

```
s(A) + C·(u(A) − u(2A)) ≥ c·u(A)        for all dyadic A < n.   (*)
```

Since claimed primes are a subset of all primes `≤ 2A`,
`u(A) ≥ ∏_{p ≤ 2A}(1 − 1/p) ≍ 1/log A` (Mertens, written), and the total
potential drop telescopes to `O(1)`. Summing (*) over `k ≤ log2 n` would
give `S(n) ≳ Σ_k 1/k ≍ log log n`: the apex. The abstract summation step
is PURE (`shell_sum_le`, `shell_sum_harmonic`, scaled `Int` sequences).

## The wall: (*) is false in the anchor range

Let `z(n)` be the largest `z` such that every prime `p ≤ z` divides `n`
(the smooth anchor initial segment; `z = 17` for `n = 510510`).
PURE (`anchor_shell_blocked`): if every prime `≤ 2A` divides `n`, every
offset `A < a ≤ 2A` shares a prime factor with the anchor itself, so
`s(A) = 0`. For primorial `n = ∏_{p ≤ z} p` this holds for all `2A ≤ z`,
while `u(A) = ∏_{p ≤ 2A}(1 − 1/p) ≍ 1/log A` and
`u(A) − u(2A) = O(1/(log A)^2)` (written, Mertens). Hence (*) fails with
ratio `→ 0` along primorial anchor shells: no constants `c > 0, C` make
(*) uniform in `A`. Computational falsifier (exact rationals):
`n = 510510, A = 8`: `s = 0`, `u = 0.1918`, `drop = 0.0175`,
`s + 2·drop = 0.0350 < u/2 = 0.0959`.

This is the same primorial obstruction shape as PR #231's shell deficit,
seen at dyadic-shell granularity; it does not disprove divergence,
because the anchor range is short: `θ(z) ≤ log n` forces `z ≲ log n`
(written), so anchor shells are only `k ≲ log2 log n`, contributing
`Σ_{k ≲ log2 log n} 1/k ≍ log log log n` of potential — negligible
against the apex `log log n`.

## Flip lemma (conditional, unproved)

**Restricted shell lemma.** There exist `c > 0, C` such that for every
`n` and every dyadic `A` with `z(n) < A` and `2A < n`,

```
s(A) + C·(u(A) − u(2A)) ≥ c·u(A) − ε(A),   Σ_{dyadic A} ε(A) = O(1).
```

If true, PURE summation + Mertens `u(A) ≳ 1/log A` + anchor-range
negligibility give `S(n) ≥ c'·log log n − O(log log log n)` for all
large `n` (written composition). Computational support (exact rationals,
checker): for primorials `210, 2310, 30030, 510510`, every restricted
shell with `A ≥ 16, 2A < n` satisfies `(s + 2·drop)/u ≥ 3/5`
(observed minimum ratio ≈ 0.67, near the heuristic `ln 2 ≈ 0.693`).
Small shells can violate it (`A = 8`, `s = 0` occurs above `z(n)` for
some `n`), so the `ε(A)` / large-`A` restriction is load-bearing, as is
`A > z(n)`.

## What is proved / not proved

PURE (core-only Lean 4.36.0, `-DwarningAsError=true` exit 0, zero
sorry/admit/native_decide/custom axioms, `#print axioms` subsets of
`{propext, Classical.choice, Quot.sound}`):
`exists_prime_dvd`, `blocker_le_offset`, `anchor_blocker_dvd_offset`,
`anchor_shell_blocked`, `boundary_prime_17`, `sumTo_le_sumTo`,
`sumTo_drop`, `shell_sum_le`, `shell_sum_harmonic`,
`drop_term_load_bearing`.

NOT proved: the restricted shell lemma; Mertens bounds for `u(A)`;
`z(n) ≲ log n`; instantiation of the abstract `Int` summation to the
real `s, u`; divergence of `S(n)` in any form. Density-one divergence
(Li) and Chojecki forced-sum bounds are not reproved or claimed new.

## Checker

`check_shell_potential.py` (passes `python3`, `python3 -O`, `--lean`;
explicit guards, no bare asserts): exact-rational shell data for the four
primorials above (anchor shells empty, restricted ratio `≥ 3/5`),
the `n = 510510, A = 8` falsifier, boundary `a = 17` selected for
`n = 30030` while shell `(8,16]` is empty, degenerate `n = 2, 3`,
blocker localization brute force for `2 ≤ n ≤ 200`, abstract summation
instance + drop-term falsifier.

## Next flip

Prove or kill the restricted shell lemma above `z(n)`: either a
short-interval sieve lower bound for offsets uncovered by claimed
primes `≤ 2A` with intra-shell blocking charged to `u(A) − u(2A)`, or a
construction (CRT-arranged claimed residues, `A > z(n)`) with
`s(A) + C·drop = o(u(A))` at arbitrarily large `A`. Either outcome
decides whether shell-potential is the eponym mechanism or another
exact wall.
