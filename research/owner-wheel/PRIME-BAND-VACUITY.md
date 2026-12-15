# Prime-band saturation: exact obstruction to the excess bridge

2026-12-12 · pinned to the exact anchored strict scan of PR #122 at `5b675c136e17baf956dd2b83e941c60b3bca85b7` and the global charge PR #130. This is an **unconditional finite theorem**, not a resolution of Erdős #460.

## Result (no greedy hypothesis)

Fix any integer endpoint `n`. Let `A ⊆ [L,U] ∩ [8,n)` be any finite set such that every `a∈A` is quarter-rough,

`Quarter n a := ∀p, Prime p → p ∣ n-a → a < 4p`,

and *proper quarter-rough*,

`HasMiddlePrime n a := ∃p, Prime p ∧ p ∣ n-a ∧ 2p ≤ a`.

Then:

```
|A| ≤ #{p prime : L < 4p ∧ 2p ≤ U}.
```

For every `a≥8`, `Quarter n a` implies `2 ∤ n-a`. Indeed `2∣n-a` would force `a<8`. Thus every quarter-rough candidate has the parity opposite to the endpoint, without assuming `n` even.

Choose for each proper quarter-rough `a` a prime witness `p` with `2p≤a<4p`. If another `c` had the same witness, `p∣c-a`. But `n-a` and `n-c` are both odd, so `2∣c-a`; `p` is odd, so `2p∣c-a`. Since `a,c∈[2p,4p)`, `|c-a|<2p`, forcing `a=c`. Hence the witness map is injective into the stated prime band.

**Exact consequence:** if `A` consists of quarter-rough candidates and `|A|` exceeds the same prime-band count, some `a∈A` has no prime divisor `p≤a/2`; this is exactly `Candidate n a` (half-rough). Under the anchored even-endpoint prime-cap hypotheses from `primorial_half_rough_forced`, that `a` was **already selected**, without the global owner-prime charge. The conditional conclusion of `primorial_quarter_supply_if_excess` is therefore not a new acquisition of proper quarter-rough offsets.

## Falsifier / boundary controls

* **Converse is false at the first possible even endpoint:** `n=10`, `L=U=a=9`. Then `n-a=1`, so `a` is half-rough, but prime `p=3` lies in the prime band, yielding `|A|=1=|band|`; strict excess fails. Lean exports `half_rough_ten_converse_fails`.
* **Prior owner-reuse witness survives:** at the 19-primorial owner `b=31` blocks `a=89` through `p=29` and `a=149` through `p=59`. Distinct primes, so no contradiction.
* **Strict boundary:** the proof uses `a<4p`, not `a≤4p`; two candidates separated by `2p` cannot both lie in `[2p,4p)`.

## Hypothesis ledger

* Finite injection: only exact quarter-roughness, the strict offset range, and a middle-prime witness. No Greedy, no anchored/unanchored choice, no evenness, no asymptotics.
* Half-rough forced selection: separately imports `Greedy true n B`, `n%2=0`, `8≤a<n`, `3Y<a`, and all prime divisors of `n` bounded by `Y`. These do **not** cross into the unconditional injection.
* **Exact missing implication:** an unconditional, same-endpoint *greedy-sensitive* estimate connecting proper quarter-rough candidate supply to actual owner rejection mass (or a truly uncovered family), sufficiently strong to force divergence of the full selected reciprocal sum for every large `n`; alternatively, construct an explicit unbounded sequence with bounded complete cost. A global capacity-excess inequality is not that bridge, because it is preempted by the non-greedy injection.

## Certification and repro

Lean source: `research/owner-wheel/PrimeBandVacuity.lean`. Exported proofs:
`quarter_middle_prime_unique`, `proper_quarter_prime_band_capacity`,
`quarter_excess_forces_half_rough`,
`quarter_excess_only_via_forced_half_rough`,
`half_rough_ten_converse_fails`.

Local Lean 4.36 / mathlib v4.36, warning-as-error: exit 0, zero `sorry` / `admit` / custom axioms; `#print axioms` on all five exports reports only `propext`, `Classical.choice`, and `Quot.sound`.

Exact stacked-head CI uses pinned Lean 4.33.1/mathlib `0df444a360eaa60ab8c11dca51a86af692955474` via `.github/workflows/owner-wheel.yml`; distinguish the GitHub Actions conclusion from the local build.

Repro from the workflow proof directory after compiling `HalfRough.olean` and `QuarterRough.olean`:

```sh
lean -DwarningAsError=true PrimeBandVacuity.lean
```

**Classification:** PROOF (finite combinatorial, Lean), FALSIFIER (prior prime-band excess as a novel supply route), EXACT WALL (pointwise greedy-sensitive mass estimate). **No full #460 resolution claimed.**
