# Height-filtered causal incidence complex

Sven's abstraction for Erdős 460 (Dec 22, 2026), formalized core-only
(no Mathlib import) in `CausalIncidenceComplex.lean`, with Lemma L in
`LemmaL.lean`.

- **Rails**: prime residue classes; rail `p` passes through offset `a` at
  endpoint `n` when `p ∣ n - a`.
- **Rungs**: offsets where distinct rails intersect (`Rung`).
- **Ladder**: transport between earlier and later owners sharing a rail,
  each step respecting chronology (`LadderStep`, `Ladder`).
- **Helix**: the ladder across dyadic shells `Nat.log2 a`, endpoint fixed.

## Theorems

- `capacity`: a rung carrying distinct primes `p₁, …, pₖ` satisfies
  `∏ pᵢ ≤ n - a`.
- `separation`: two rungs sharing rails `p₁, …, pₖ` force `∏ pᵢ ∣ b - a`.
- `rough_two_rail_height`: a rough rung with two rails above its offset
  satisfies `a * a + a < n`.
- `no_two_common_rough_rails`: two distinct rungs below both of two shared
  rails cannot exist.
- `ladder_le`, `ladder_step_chronology`, `helix_capacity`: chronology,
  shell monotonicity, and capacity preservation at the fixed endpoint.

## Lemma L

`LemmaL.lean` prices single-rail accumulation across dyadic shells.

- `rail_shell_count_le`: shell `k ≥ 1` contains at most `(2^k - 1) / p + 1`
  hits on prime rail `p`.
- `one_rung_per_shell`: if `p ≥ 2^k`, that shell contains at most one hit.
  Sharpness: `two_rungs_when_p_eq_pow_sub_one` at `p = 2^k - 1`.
- `lateHits_length_le_one` / `late_rail_price_le_one`: the height filter
  `a < p` leaves at most one late rung per rail, globally.
- `rail_shell_price_le`: scaled shell charge `∑ 2^k / a` is at most the
  hit count.
- Falsifiers: unfiltered rail `2` at `n = 17` already exceeds harmonic
  price `2`; modulus `1` fills a shell; dropping `a < p` restores two
  hits in one shell.
- **EXACT WALL**: per-rail late uniqueness does not bound the growing set
  of distinct late-blocked offsets, and does not compare that collapsed
  mass with forced weight at the same endpoint.

The defining invariant is arithmetic capacity, not mere connectivity:
those are the constraints the topology must preserve.

## Exact label

Elementary mechanism theorems, Lean exit 0 with `-DwarningAsError`,
standard axioms only (`propext`, `Classical.choice`, `Quot.sound`),
independent brute-force replay in `replay.py` (positive, falsifier, and
boundary controls; passes under `python3 -O`). Erdős 460 (i)/(iii) remain
open. No closure, novelty, or priority claim.
