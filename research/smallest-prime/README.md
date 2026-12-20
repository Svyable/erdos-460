# Erdős 460(iii) at actual endpoints: adversary test and smallest-prime reindexing

**Status: internal research note, not a submission.** `erdos_460.parts.iii` stays open.
Nothing here is conditional on a conjecture; the numerics are exact finite
computations on specific integers, and the Lean file is a finite identity.

Normalization (FC): `Rough n a` means no prime `p ≤ a` divides `n - a`, and

    R(n) = Σ_{1 ≤ a < n, Rough n a} 1/a.

By the tail lemma (PR #276) and DIVERGENCE-GAP.md, (iii) needs a lower bound for
the mass of `R(n)` in the bands `log n ≤ a ≤ n^ε`, **uniform in every n**.

## 1. Method and why it was chosen

The question was whether some sequence of actual endpoints keeps `R(n)` bounded,
or whether the every-n lower bound is visible at real `n`. The strongest test is
an adversary that picks `n` to make `R(n)` as small as possible:

1. For each prime `p ≤ Y0`, choose `n mod p` by coordinate descent to minimize the
   weighted survivor mass `Σ_{a ≤ L} 1/a` over offsets not yet killed
   (`a ≡ n mod p`, `a ≥ p` kills `a`).
2. Glue the residues by CRT into `r0 < Y0#`, then try the lifts
   `n = r0 + k·Y0#`, `1 ≤ k ≤ K`, and keep the one with the smallest exact mass up
   to `Y2`.
3. Measure that actual `n` band by band, `a ∈ [2^j, 2^{j+1})`, up to `Y1`, exactly
   (every prime up to `Y1` is used, not only `p ≤ Y0`).

Baselines: the primorial `n = Y0#` (all small primes divide `n`) and random
residues mod `p ≤ Y0` with the same lift search.

This avoids the two known dead ends on purpose: it does not run a sieve at
`s ≈ 1` (the parity wall in DIVERGENCE-GAP.md), and it does not fix a prime set
in advance (the obstruction in research/rough-parity/RESIDUE-LIMITS.md). The
adversary controls every residue it can control, and the measurement is exact.

`adv.c` is the program (`gcc -O2 -o adv adv.c -lm`;
`./adv Y0 L K Y2 Y1 mode`, mode 0 adversary, 1 primorial, 2 random). It was
checked against a Python brute force at `n = 210` (both give 1.552207), and the
CRT step asserts every residue.

## 2. Results (exact, `Y1 = 2^30`, `L = 2^24`, `K = 200`, `Y2 = 2^20`)

| endpoint | log10 n | R(n) restricted to a < 2^30 |
|---|---|---|
| adversary, Y0 = 100 | 38.5 | 1.8756 |
| adversary, Y0 = 200 | 84.1 | 1.7873 |
| adversary, Y0 = 300 | 122.6 | 1.7493 |
| primorial 200# | 81.9 | 1.8436 |
| random residues, Y0 = 200 | 84.1 | 2.8614 |

Band masses (full logs in `runs/`); the last column is the heuristic
`e^{-γ}/j ≈ 0.5615/j`:

| band 2^j | adv 300 | adv 200 | primorial 200 | random 200 | 0.5615/j |
|---|---|---|---|---|---|
| 2^5 | 0 | 0 | 0 | 0.1090 | 0.1123 |
| 2^7 | 0 | 0 | 0.0304 | 0.0931 | 0.0802 |
| 2^8 | 0.0021 | 0.0272 | 0.0964 | 0.0433 | 0.0702 |
| 2^10 | 0.0487 | 0.0506 | 0.0633 | 0.0548 | 0.0562 |
| 2^14 | 0.0387 | 0.0381 | 0.0378 | 0.0402 | 0.0401 |
| 2^20 | 0.0274 | 0.0274 | 0.0275 | 0.0274 | 0.0281 |
| 2^25 | 0.0220 | 0.0220 | 0.0220 | 0.0220 | 0.0225 |
| 2^29 | 0.0190 | 0.0190 | 0.0190 | 0.0190 | 0.0194 |

What this shows:

- The adversary empties the bands up to about `Y0`, which is the `log n` scale
  (Y0 = 300 at `n ≈ 10^122.6`, `log n ≈ 282`).
- From about `2^10` on, all four endpoint types agree to three digits, and
  `j · band ≈ 0.55`, about 2% under the heuristic. The adversary's choices have
  no visible effect there.
- So there is no candidate bounded subsequence. Making `R(n)` small at real `n`
  buys at most the bands below `log n`, a bounded amount.

## 3. Where the wall is, with numbers

The missing input is exactly the uniform statement the table suggests:

> for every `n` and every `A` with `C log n ≤ A ≤ n^ε`, the band `[A, 2A)` holds
> rough-offset mass `≫ 1/log A`.

At `A = 2^20` and `n ≈ 10^122` the observed band mass is 0.0274 against 0.0281
predicted, for every endpoint tried. But each band is a linear sieve at level
`s ≈ 1` (`A`-rough integers in an interval of length `A`), where the sieve lower
bound is 0, and Li (arXiv 2606.17955) gets the bound only for almost all `n`.
An adversary that chooses `n` by CRT can only fix residues for primes up to about
`log n`, which is why the numerics recover; turning that into a proof for primes
in `(log n, A]` needs a non-sieve input (a Cramér-type statement for rough
numbers in short intervals). None is known. The wall stands where
DIVERGENCE-GAP.md put it; this note adds that it is not an artefact of the
endpoints tried.

## 4. Lean: the rough sum indexed by smallest primes

`SmallestPrimeReindex.lean` proves, with standard axioms only (CI audits it):

- `forced_weight_eq_owner_sum`: for every `n`,
  `weight n (roughSet n) = [n ≥ 2]·1/(n-1) + Σ_{p ∈ owners n} 1/(n % p)`,
  where `owners n` = primes `p < n`, `p ∤ n`, with `n / p` free of primes `< p`.
  The bijection sends a rough translate `m ≥ 2` to `m.minFac`, and `p` back to
  `n - n % p = p · (n / p)`.
- `own_spec`, `minFac_spec`: the two directions of that bijection.
- `owner_large`: an owner with `p² > n` has `n / p = 1`, so the owners above
  `√n` are exactly the primes in `(n/2, n)`.

This turns (iii) into a statement about primes: divergence means
`Σ_{p owner} 1/(n mod p) → ∞`. The band `a ∈ [A, 2A)` becomes owners `p > A`
with `n mod p ∈ [A, 2A)` and `⌊n/p⌋` free of primes `< p`. The reindexing is
exact, but it does not move the wall: the uniform count of such owners is the
same short-interval rough-number question.

`check_reindex.py` checks the identity in exact rational arithmetic for
`n = 2..3000` (no mismatch).
