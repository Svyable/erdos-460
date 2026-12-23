# Height-filtered causal incidence complex

Sven's abstraction for Erdős 460 (Dec 22, 2026), formalized core-only
(no Mathlib import) in `CausalIncidenceComplex.lean`.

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

The defining invariant is arithmetic capacity, not mere connectivity:
those are the constraints the topology must preserve.

## Exact label

Elementary mechanism theorems, Lean exit 0 with `-DwarningAsError`,
standard axioms only (`propext`, `Classical.choice`, `Quot.sound`),
independent brute-force replay in `replay.py` (positive, falsifier, and
boundary controls; passes under `python3 -O`). Erdős 460 (i)/(iii) remain
open. No closure, novelty, or priority claim.

Next flip: charge ladder transport across shells with `capacity` +
`separation` as the pricing invariant for late owners (cross-shell
blocker pricing / weight − squareLoss wall).
