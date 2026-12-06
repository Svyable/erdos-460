# 5. Gap register

No step was found BROKEN. The open items are formalisation gaps, dependencies on unverified
citations, and exposition issues.

| ID | Claim / step | Kind | Severity | Status / proposed action |
|---|---|---|---|---|
| G1 | C1 (42N), whole proof | formalisation | was high | **CLOSED in our build**: `Mean42.proper_mean_le_42` (standard axioms). It still needs to pass CI on GitHub (see LEAN.md). |
| G2 | C3 §2 (★), uniform L1 tail | formalisation | high | Open. C3 and C5 rest on it. Most of the machinery now exists in Mean42.lean (levels, D_j count, dyadic blocks). See REPAIRS R4. |
| G3 | C3 §3, measure construction on Ẑ and Portmanteau | formalisation | medium | Open. It can be avoided for density-type consequences by working with periodic truncations only (as C6 does). |
| G4 | C4 <1>4, Φ(x,y) ≪ x/log y, Mertens and Chebyshev | unverified citation | medium | Open. The qualitative claim is covered by C5. Keep the quantitative rate labelled "conditional on classical sieve bounds". |
| G5 | C7, Nagura 1952 | accepted background | low | The primary source was not re-read. The finite list was independently reproduced (n ≤ 60,000). |
| G6 | C3 §1, central-binomial prime bound | formalisation | low | Mathlib has the ingredients (`Nat.centralBinom`, `primorial_lt_four_pow`). Easy target. |
| G7 | conventions: s (ElementaryProper) vs c (ZeroLiminf) vs b (Lean) | exposition | low | Add a notation table (REPAIRS R2). |
| G8 | ElementaryProper §1 text: "H_y ≥ 1+ℓ/2" | exposition | none | True; the Lean proof uses the weaker H_y ≥ ℓ/2, which suffices. |
| G9 | `Finite sieve count audit` workflow failed at 4e482b4 (run 47710891931) | CI | medium | SieveCounts.lean:27 used the removed constant `Finset.erase_erase`. A later branch commit (b1c3b96, "replace removed Finset.erase_erase") targets this; check its CI. We did not touch SieveCounts.lean. |
| G10 | README of PR #3 says the 42N argument is "not yet formalized" | stale text | low | True at 4e482b4. Update it once this branch's Lean passes CI (REPAIRS R1). |
| G11 | C6/C8 Lean pieces vs written statements | statement fidelity | low | Spot-checked `ReservedPrime` and `prime_used`; not exhaustively compared with the prose. |

No counterexample was found to any claim in PR #3. Search scope: exact greedy values for
n ≤ 60,000; the universal envelope U(n), which bounds every admissible family; an adversarial
proper-first greedy; and profinite Monte Carlo up to D = 10^6. See 06-NUMERICS.md.
