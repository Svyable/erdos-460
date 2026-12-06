# ProofBot review of PR #3 (Erdős #460, proper-only work)

Lamport-style review (WWresearch/lamport-proof method: freeze → convert → forward → reverse),
frozen at PR #3 head `4e482b4`. Model-assisted review artifacts, not a referee report. **#460 is
not solved.** The full truncated divergence question and pointwise divergence of the rough-only
sum remain open.

| Claim | Verdict | Notes |
|---|---|---|
| C1 uniform 42N mean, any admissible family | **SURVIVES; Lean, CI-verified** (mean42.yml) | `Mean42.proper_mean_le_42`, standard axioms |
| C1a window ≤ 84 / Markov | SURVIVES; window lemma Lean, CI-verified | |
| C2 limsup = ∞ (both conventions) | SURVIVES; Lean (PR #3 CI, rebuilt locally) | |
| C3 limiting law, (★), exponential tail | SURVIVES (written) | (★) is the key unformalised lemma (G2) |
| C4 zero liminf, rate (1+log log y)/log y | SURVIVES conditional on classical sieve inputs | citations unverified (G4) |
| C5 elementary zero liminf, O(1/√L) | SURVIVES (written) | depends on (★) |
| C6 no atom at zero, finite density form | SURVIVES (written) | |
| C7 exact zeros | SURVIVES conditional on Nagura 1952 | lists reproduced to n = 60,000 |
| C8 reservation partition, prefix obstruction | SURVIVES | checked exhaustively for n ≤ 2,500 |

No BROKEN step and no counterexample found. See [01-FROZEN](01-FROZEN.md),
[02-CONVERSION](02-CONVERSION.md), [03-FORWARD](03-FORWARD.md), [04-REVERSE](04-REVERSE.md),
[05-GAPS](05-GAPS.md), [06-NUMERICS](06-NUMERICS.md), [07-REPAIRS-AND-NEXT](07-REPAIRS-AND-NEXT.md),
and [LEAN](LEAN.md).

Credit: Eric Li (arXiv:2606.17955) for the #1210 average-order theorem used in PR #1; Chojecki
for the rough-sum reduction recorded on erdosproblems.com; the PR #3 notes for the arguments
reviewed here. No novelty or priority is claimed by this review.

## Almost-all follow-up (`almost-all/`)

- `NOVELTY.md`: density-one divergence of the truncated sum is **known**. It is an immediate
  corollary of Li, arXiv:2606.17955 (unrefereed), together with forced roughness.
- `ALMOST-ALL.md`: an elementary alternative proof (complete periods plus Abel summation), with
  a uniform bound Var R_D < 2.17, a Lamport hierarchy and a gap register. It claims no novelty.
- `REDTEAM.md`: a separate adversarial pass. `check_variance.py`: exact closed-form numerics.
- Pointwise divergence (#460 itself) remains **open**.
