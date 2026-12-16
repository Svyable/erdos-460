# 460(iii) divergence side: where the proof stops

Internal research note. Not a submission and not a claim about (iii). FC
`erdos_460.parts.iii` stays open.

## What is proved (Lean, this folder and the repo)

* Every rough `a < n` is selected by the greedy rule (`rough_forced`, repo), so
  `R(n) = Σ_{1 ≤ a < n, P⁻(n−a) > a} 1/a` is pure arithmetic.
* For `a ≥ √n`, rough ⇔ `n − a` prime; that tail is `O(1)` (repo L1 notes).
* Exact CRT baselines for one and two offsets (`PairSurvival.lean`).
* Band killing ⇔ Jacobsthal run (`BandKilling.lean`); `n ≡ 12 mod 30030` kills
  `[14, 28)`; no residue built from primes ≤ 13 kills a band of length 22.
* Primorial kill extends exactly to the next prime (`RoughL1Reduction.lean`).

So divergence is equivalent to: uniformly in `n`,
`Σ_{A dyadic, A ≤ √n} S_A(n) → ∞`, where
`S_A(n) = Σ_{A ≤ a < 2A, P⁻(n−a) > a} 1/a`.

## Numbers (`audit/band_sums.py`)

Per-band sums match the sieve heuristic `S_A ≈ e^{−γ}/log₂(A) ≈ 0.56/k` for
`A = 2^k`: at `k = 12` the data give `0.044·12 ≈ 0.53`. For
`n = 5·23# = 1115464350` the first three bands are exactly zero (killed by the
primorial), and later bands carry the sum. `R(n)` restricted to `a < √n` is
about 0.8 to 1.7 for `n ≈ 10^8 to 10^9`, growing like `log log n`.

## The gap

1. Bands with `A ≲ log n` can be killed: for each `A` some `n` (of size about
   `e^{2A}`) kills `[A, 2A)` by CRT, because the Jacobsthal run of the primorial
   of `2A` exceeds `A`. So the divergence has to come from bands in
   `[log n, n^ε]`, and it must hold for every `n` at once.
2. In such a band, `S_A(n)` is the sieve of an interval of length `A` by all
   primes up to `2A`. Sifting level equals interval length (`s ≈ 1`). The linear
   sieve lower bound is `f(s) = 0` for `s ≤ 2`, so it gives nothing. Sifting only
   to `A^{1/2}` gives a positive lower bound (`f(3) > 0`), but the primes in
   `(A^{1/2}, 2A]` must then be removed one by one. Each removes at most one or
   two survivors, there are about `2A/log A` of them, and the expected number of
   survivors is about `A/log A`. Weighted by `1/a` and summed over bands, the
   main term and this error are both about `2 log log n`: same order, so the
   union bound cannot win. This is the parity barrier in Jacobsthal form.
3. What would close it: a lower bound, uniform in `n`, for integers with no
   prime factor below `A` in intervals `(n − 2A, n − A]` with
   `log n ≤ A ≤ n^ε`, summed over dyadic `A`. Known short-interval results give
   this for almost all `n` (Li, arXiv:2606.17955, by averaging over `n`), not for
   every `n`. A proof of (iii) has to remove exactly that averaging.

Nothing here reduces (iii) to a weaker known theorem.

## Check: does a blank prefix suppress later scales? (`audit/primorial_trap.py`)

Endpoints `n = k·D#` near `10^10` for `D = 13, 17, 19, 23, 29` (12 each) against
60 random endpoints, summing `1/a` over rough `a` in dyadic bands past `D` up
to `10^5`. Output in `audit/primorial_trap.out`.

Primorial endpoints carry the same or slightly more mass past `D`
(0.58 to 0.69 against 0.56 to 0.66 for random endpoints). The first band past
`D` runs high, because below `q²` the survivors are exactly primes and every
prime above `D` passes the primes up to `D` automatically. Later bands swing both
ways (band z-scores from −5.8 to +3.6 against random sampling), but no band is
lower for every `D`, and the totals past `D` are higher. In this range a blank
prefix does not pass suppression on to larger scales.
