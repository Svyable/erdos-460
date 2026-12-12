# Real owner-flow verification receipt

Date: 2026-12-12.

This is a source-specific local receipt. The independent hosted exact-head
workflow remains a separate gate; queued jobs are not a green result.

## Exact inputs

- Lean 4.33.1.
- Mathlib commit: `0df444a360eaa60ab8c11dca51a86af692955474`.
- `AcquisitionFixedPoint.lean` Git blob: `8f72fe48981c6466fd41659726ad9fea33f56ea1`.
- `RealOwnerFlow.lean` Git blob: `fca146c272064f6490c6fa348e7bc6ced0f03a5e`.
- `check.py` Git blob: `2c1ceed990118f582ce5fe10fb03eec67e1cfbdb`.

The shared read-only Mathlib cache had the exact pinned Git head; all eight
dependency package heads were independently checked against its lake manifest.
The core was freshly compiled with the same Lean executable. The real adapter
then ran in two fresh Lean processes with warnings treated as errors; their
complete axiom-report logs were byte-identical. Both commands exited zero.

The explicit final audit passed all 25 printed core reports and all 12 exact
named adapter reports. Only `propext`, `Classical.choice`, and `Quot.sound`
occurred. The source scan found no sorry, admit, native_decide, axioms, or
constant declarations. Failed intermediate cast elaborations are not included
in this receipt.

## Twelve adapter declarations

All use namespace `Erdos460.RealOwnerFlow`.

1. `mem_owners`
2. `fullCost_eq_greedy`
3. `fullCost_eq_ledgerCost`
4. `bounded_witness_real`
5. `legal_mem_owners`
6. `delayed_row_has_legal_owner`
7. `fractional_cut`
8. `actual_fractional_cut`
9. `total_capacity`
10. `full_budget`
11. `cost_lower_bound`
12. `same_endpoint_obstruction`

## Independent arithmetic controls

Both `python3 check.py` and `python3 -O check.py` exited zero with:

    PASS 149 actual endpoints; 4226 rows; 1336 split rows; 5510 complete cuts;
    full-cost, omitted-owner and empty controls

A separate JavaScript exact-rational implementation returned the same four
counts. In the actual history at n=397, d=12 has legal owners 1 and 2. A unit
row split equally between them has zero excess under half-unit capacities;
pretending only owner 1 is legal creates a false half-unit cut deficit.

## What the receipt does not establish

These are finite identities and implications on the full actual owner inventory.
There is no proof of the logarithmic supply estimates, no small-excess allocation,
no maximum-flow existence theorem, and no resolution of Erdős #460.
All hypotheses in the same-endpoint implication retain the same n and tau.
