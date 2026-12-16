# Erdős #460(iii) — exceptional set is periodic; moments cannot empty it (2026-12-16)

Labels exact: Lean theorems unconditional; computation computational only;
(i)/(iii) remain OPEN. `GoodScaleMassUnbounded` is not proved. Script:
`research/check_460_exceptional_period.py` (passes under `python3 -O`).

## THEOREM (Lean, unconditional, `tail/RoughLevBridge.lean`)
- `rough_add_period` / `bandWeight_add_period` /
  `bandWeight_add_mul_period`: at fixed scale `k`, once the band lies
  below `n`, shifting `n` by any common multiple `M` of the primes
  below the band top `2^(k+1)` (e.g. the primorial) leaves
  `bandWeight n k` unchanged — roughness of `a` sees only `n mod p`,
  `p ≤ a`.
- `card_bad_translates_le`: one bad `n` (`bandWeight n k < t`)
  propagates to `n + jM` for all `j`; the window `[n, n + JM)` contains
  at least `J` bad values. Bad density at scale `k` is at least `1/M`
  in every period window anchored at a bad `n`.
- `good_of_bad_card_lt` / `good_of_deficit_lt`: exact elimination
  criteria. Bad count `< J`, resp. total deficit
  `∑_{[n,n+JM)} (1 - bandWeight m k) < (1 - t)J` (mean deficit
  `< (1 - t)/M`), implies `t ≤ bandWeight n k`. This is the precise
  averaging input a proof of (iii) via `n`-windows would need.
- `paleyZygmund_good_card`: finite Paley–Zygmund. Nonnegative `f`,
  threshold `t ≥ 0`: either `∑ f ≤ t|W|` or
  `(∑ f - t|W|)^2 ≤ |{t ≤ f}| · ∑ f^2`. Second moment lower-bounds
  the good count; it never empties the bad set.

## FALSIFIER (Lean control + computation)
- `secondMoment_ge_not_forall_pos` (Lean): for every `m`, some
  `0 ≤ f ≤ 1` has first and second moments over `range (m+1)` both
  `≥ m`, total squared deficit `∑(1-f)^2 ≤ 1`, yet `f 0 = 0`. Moment
  data alone cannot eliminate an exceptional point — strengthening
  `mean_ge_not_forall_pos` from first to second moment.
- Computation: bad propagation at `k=3, n=17, t=1/20, M=30030, J=3`:
  bad count `4014`, density `0.0446`, versus the propagation floor
  `1/M = 0.000033`. The elimination hypothesis at `k=2, t=1/20, J=2`
  fired `0/210` times: mean deficit is `≈ 1 - 0.54/k`, while the
  criterion demands mean deficit `< (1-t)/M ≈ 0.0045`. Boundary:
  `M=30` is not a period at `k=2` (prime `7` missing; first change
  `n=14`, `0 → 1/7`), so the full primorial period is essential.

## EXACT WALL / strategy verdict
`n`-window averaging (first or second moment) cannot feasibly eliminate
the exceptional set at scale `k`: it must certify bad density below
`1/M` with `M` primorial in `2^(k+1)` — for low-band scales
`2^k ≲ n^(1/4)` this period dwarfs any feasible window, and moment
bounds give bad density `O(1)`, not `o(1/M)`. The surviving routes are
the ones that do not average over `n`: (a) pointwise lower sieve at one
scale in every block of scales for fixed `n` (LEV route, PR #275 held),
or (b) averaging over scales `k` for fixed `n`, i.e. exactly
`BandMassUnbounded` / `GoodScaleMassUnbounded`. Next flip: a fixed-`n`
scale-block lower bound `∑_{k∈block} bandWeight n k ≥ δ` with `δ`
independent of `n` (then good-scale extraction across blocks), or a
bounded-subsequence construction bad at all scales simultaneously —
period propagation shows it must deplete every residue class mod `M_k`
at each scale `k`, not merely one progression.
