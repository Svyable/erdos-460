# Erdős 460(iii): short-range lemmas (internal)

**Status: internal supporting results. Not a submission, not a proof of any
FC statement, no novelty claim.** Under the repository policy only a full,
unconditional Lean proof of the exact FC statement `erdos_460.parts.iii`
counts as a result; nothing here does that.

Library `ShortRange` (Lean 4.36.0, narrow Mathlib v4.36.0 imports only; no
`sorry`, no custom axioms, no `native_decide`). Build with
`lake build ShortRange`; audit with `lake env lean shortrange/audit/Axioms.lean`.
Every listed theorem depends only on `propext`, `Classical.choice`,
`Quot.sound` (the executable certificates use `decide +kernel`, checked by
the kernel).

`Proper n a` in `BandKilling.lean` is FC's definition verbatim
(`∃ p, p.Prime ∧ p ≤ a ∧ p ∣ n - a`); `Rough n a` is its negation.

## PairSurvival.lean (step 3: exact baseline)

- `card_filter_forall_mod`: for a finset `Q` of primes, the number of
  `x < ∏ Q` passing independent coordinate tests `S p (x % p)` is
  `∏ #{r < p | S p r}` (CRT).
- `single_survival_count`: `#{n < ∏ Q | ∀ p ∈ Q, n ≢ d} = ∏ (p - 1)`.
- `pair_survival_count`: `#{n < ∏ Q | ∀ p ∈ Q, n ≢ d, n ≢ e} =
  ∏ (if d ≡ e mod p then p - 1 else p - 2)`.
- `survives_iff`: for `a ≤ n`, `p ∤ n - a ↔ n % p ≠ a % p`.

## BandKilling.lean (step 4: Jacobsthal runs)

- `exists_killed_iff_exists_run`: some `n ≥ s + L` kills the band
  `[s, s+L)` with the primes of `Q` iff some `L` consecutive integers are each
  divisible by a prime of `Q`.
- `proper_of_killed`: with primes `≤ y ≤ s`, a killed band is all proper.
- `proper_of_small_primes_dvd`: if every prime `≤ y` divides `n`, every
  offset `2 ≤ a ≤ y` is proper, so the rough sum below `y` is just `a = 1`.
- `proper_of_mod_30030`: every `n = 30030k + 12` (`k ≥ 1`) makes all
  offsets `14..27` proper.
- `killers14_28_length`: exactly 72 residues mod 30030 kill `[14, 28)`.
- `exists_band21_proper` and `no_band22_killed`: `j(13#) = 22`; some residue
  kills 21 consecutive offsets above 13, none kills 22.

Not formalized: Iwaniec's `j(x#) ≪ x² log² x` (not in Mathlib).
