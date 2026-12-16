# Erdős #460(iii) — primorial recovery + averaging wall (2026-12-16)

Labels exact: Lean theorems below are unconditional; computation is
computational only; (i)/(iii) remain OPEN. `GoodScaleMassUnbounded` is
not proved. Script: `research/check_460_primorial_recovery.py`.

## THEOREM (Lean, unconditional, `tail/RoughLevBridge.lean`)
- `bandWeight_eq_zero_of_forall_prime_dvd`: if every prime `p < 2^(k+1)`
  divides `n` and `k ≥ 1`, then `bandWeight n k = 0` (prime divisor of
  `a` divides `n - a`). Primorial `n = k·y#` kills exactly the initial
  bands `2^(k+1) ≤ y+1`.
- `bandWeight_eq_zero_of_forall_prime_dvd_pred`: same for `n - 1`,
  `k ≥ 2` (prime divisor of `a - 1`); boundary survivors `a=1,2` are
  the exact `3/2` control for `n = k·y# + 1`.
- `exists_prime_not_dvd_of_goodScale`: a good scale (`c/k ≤ bandWeight`,
  `c>0`) forces some prime below the band top to not divide `n` —
  suppression is confined to initial scales, while `lowBandScales`
  reaches `k ≈ log₂n/4` and `log n ≈ y` for primorial `n`.
- Averaging: `exists_ge_mean` (some `n` in a window attains the mean),
  `one_sub_mul_card_bad_le` / `one_sub_mul_card_bad_bandWeight_le`
  (reverse Markov: `(1-t)·|{n∈W : bandWeight n k < t}| ≤ Σ_{n∈W}
  (1 - bandWeight n k)`, using `bandWeight ≤ 1`).

## FALSIFIER (computational + Lean control)
- Primorial stall falsified in tested range: good-scale mass at
  `c = 1/4` grows `0.250 (19#) → 1.264 (67#)`, `lowBandSum 0.078 →
  0.774`, every `10 ≤ k ≤ k_max` has `k·bandWeight ≥ 0.47` at `67#`
  (prediction `≈0.55`; exact residue-mean `k·mean = 0.525…0.544` for
  `k = 8…16`). One dip at `53#` (`1.097 → 1.035`) when suppression
  reaches band `k=5` before new scales compensate — growth is
  `~Σ 1/k` over recovered scales, not monotone. Exact controls pass:
  `n=kP` rough through `y` is `1`, `n=kP+1` through `y+1` is `3/2`.
  Growth on primorials rules out that bounded-subsequence
  construction in range, not the worst case.
- `mean_ge_not_forall_pos` (Lean): mean `≥ m/(m+1)` on a window is
  compatible with a zero in the window, for every `m`. Averaging
  gives existence / small bad proportion, never pointwise (iii).

## EXACT WALL
Convert an average lower bound `bandWeight · k ≳ c` (residue-mean
`≈0.54`, sieve/Mertens input) into `GoodScaleMassUnbounded c` for
*every* large `n`: exceptional-set elimination. Reverse Markov bounds
the bad proportion per scale; (iii) needs the exceptional set empty
simultaneously across scales. Next flip: second-moment / variance
bound over `n`-windows strong enough to beat the union bound over
`k ≤ log₂n/4` scales, or a pointwise lower sieve at one scale in
every block of scales (LEV route, PR #275 held).
