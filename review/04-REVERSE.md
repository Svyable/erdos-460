# 4. Reverse audit (conclusion → obligations)

For each headline conclusion we list what must be true, and where it is discharged.

| Conclusion | Obligations | Discharged by | Status |
|---|---|---|---|
| liminf P_b ≤ 84 (bounded liminf) | C1 for greedy families | Lean `greedy_proper_mean_le_42`, `exists_small_in_window` | closed (our build) |
| limsup P_b = ∞ | forcing + Σ1/p = ∞ | Lean (PR #3) | closed (PR #3 CI + our rebuild) |
| μ_b exists, E μ_b ≤ 42 | V_D monotone, E V_D ≤ 42, periodicity | C1 (Lean) + C3 <1>3 (written) | periodicity lemma is in Lean (`proper_offsets_periodic`); measure construction is written only |
| weak convergence | (★) + periodic averages | C3 <1>2 (written) | written |
| exponential tail of μ_b | θ_k bound, Tonelli, Markov | C3 <1>6 | written |
| liminf P_b = 0 | suppression + conditional mean → 0 | C5 (elementary; needs (★)) or C4 (classical inputs) | written; C5 depends on (★) |
| Pr(V = 0) = 0 and finite density | witness lemma, 2nd moment, reservation → 0 | C6 (Lean has the witness, reservation and pair algebra pieces) | written |
| P_b(n) > 0 for n ≥ 75 | Nagura + finite check | C7 | conditional on Nagura |

Hidden-dependency findings:
1. **C5 depends on (★) from C3 §2**, not merely on C1: the conditioning step needs the
   L1 tail estimate to pass from truncated to full progression means. C3 §2 is therefore the most
   important unformalised lemma in the PR. Several results rest on it: weak convergence, the
   elementary zero liminf, and the conditional means.
2. **C6's finite-density form is independent of (★)** (it only needs periodic truncation), as the
   note says. It is therefore the cleanest next formal target after C1.
3. **C4's rate needs imported analytic inputs.** The qualitative zero-liminf claim does not need
   them, because C5 gives it.
4. Nothing in PR #3 claims the full truncated question; README and notes are consistent with that.
