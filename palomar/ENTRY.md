# Palomar registration package: Erdős 460(ii)

Status: **prepared, not submitted.** Nothing here has been sent to Palomar. The registry ID is not yet known; every place that needs it uses the placeholder `PALOMAR-YYYY-MM-DD-NNNNNN`.

Honest label: **Lean + CI-checked** (exact-head build, named axiom audit, Comparator with nanoda and con-ron). **Self-assessed, unrefereed.** It settles the Formal Conjectures reading of part (ii) only, in the negative. Parts (i), (iii) and the Erdős–Graham variant remain open.

## Registry fields

- **Title:** Erdős 460(ii): Nondivergence of the proper-only reciprocal sum
- **Author / responsible maintainer:** Sven Hardy Benson
- **arXiv subjects:** math.NT (primary)
- **MSC2020:** 11A05 (multiplicative structure; gcd), 11N37 (asymptotic results on arithmetic functions), 68V15 (theorem proving). 11B83 (special sequences) is a possible extra; decide before submitting.
- **Licence:** MIT AND Apache-2.0 (copied Formal Conjectures definitions keep Apache-2.0)
- **Repository:** https://github.com/Svyable/erdos-460
- **Revision to register (proposed):** `cd959ecbb442e22041ac9cf6befbc05fb60f117b` (head of branch `palomar/erdos460-ii`, the isolated snapshot). A branch name is never the registry revision.
- **Comparator config:** `comparator-fc460.json`
- **Challenge module:** `FC460Challenge` (imports Mathlib only; three intentional statement holes)
- **Solution module:** `FC460Bridge` (does not import the challenge)
- **Metadata:** `formalization.yaml` (v0.4) at the pinned revision
- **Toolchain:** leanprover/lean4:v4.36.0, Mathlib pinned in `lake-manifest.json`
- **Permitted axioms:** `propext`, `Classical.choice`, `Quot.sound` (no `sorryAx`, no `native_decide` axioms)

## Abstract (draft)

> Fix n and run the greedy scan of Erdős Problem 460 as encoded in Formal Conjectures: 0 is selected (anchored convention), 1 is always selected, and each later a < n is selected when n − a is coprime to n − b for every earlier selected b. Call a selected a with 0 < a < n *proper* if some prime p ≤ a divides n − a. Erdős asked whether the reciprocal sum over the proper selected values tends to infinity as n → ∞. We give a Lean 4 proof that it does not. In every dyadic interval (m, 2m] there is an n whose proper-only sum is at most 84, and for every B > 42 there are arbitrarily large n with proper-only sum at most B. Both bounds hold in the anchored and the unanchored scan conventions. This answers the Formal Conjectures statement `erdos_460.parts.ii` in the negative. It says nothing about the full sum or the complementary rough sum (parts (i) and (iii)) or the Erdős–Graham variant, which remain open, and it is tied to the Formal Conjectures reading of a problem whose original wording is ambiguous.

## Exact Lean statements (from `FC460Challenge.lean`)

```lean
namespace FCReference.Erdos460

theorem properSum_dyadic (b : Bool) (m : ℕ) (hm : 0 < m) :
    ∃ n ∈ Finset.Ioc m (2*m), properSum b n ≤ 84

theorem properSum_frequently_le (b : Bool) (B : ℝ) (hB : 42 < B) (K : ℕ) :
    ∃ n > K, properSum b n ≤ B

theorem erdos_460_parts_ii_neg :
    ¬ Filter.Tendsto (properSum true) Filter.atTop Filter.atTop
```

The definitions `greedyPrefix`, `selected`, `Proper`, `Rough`, `totalSum`, `properSum`, `roughSum` are byte-for-byte the Formal Conjectures ones (checked against FC main 3bc39c3ca064f803f3c959ece04039846e6b3b33, `FormalConjectures/ErdosProblems/460.lean`; identical 1,212-character block), moved into the namespace `FCReference.Erdos460`. `erdos_460_parts_ii_neg` is literally `¬` of FC's `erdos_460.parts.ii` statement.

## Comparator config (`comparator-fc460.json`)

```json
{
  "challenge_module": "FC460Challenge",
  "solution_module": "FC460Bridge",
  "definition_names": [
    "FCReference.Erdos460.greedyPrefix",
    "FCReference.Erdos460.selected",
    "FCReference.Erdos460.Proper",
    "FCReference.Erdos460.properSum"
  ],
  "theorem_names": [
    "FCReference.Erdos460.erdos_460_parts_ii_neg",
    "FCReference.Erdos460.properSum_dyadic",
    "FCReference.Erdos460.properSum_frequently_le"
  ],
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "enable_nanoda": true
}
```

## Verification record

| Commit | What it is | Workflow run | Result |
| --- | --- | --- | --- |
| `cd959ec` | isolated snapshot head (proposed revision) | [49687150421](https://github.com/Svyable/erdos-460/actions/runs/49687150421) (push, 15 Dec 2026 6:50 PM CT) | success: integration job on the exact head, plus pinned `83fdf3b` replay |
| `344da6a` | main HEAD | [49724690026](https://github.com/Svyable/erdos-460/actions/runs/49724690026) (workflow_dispatch, 15 Dec 2026 ~11:20 PM CT) | success: integration job on main HEAD, plus pinned `83fdf3b` replay |

Each run builds `FC460Bridge` with warnings as errors, asserts that the five audited declarations depend only on the three permitted axioms, then runs Comparator with nanoda and con-ron.

## Still to do before submitting (user decisions)

1. **Revision authorship.** `cd959ec` is authored "Claude <noreply@anthropic.com>", which breaks the house rule that commits are authored as Sven Benson. Options: (a) register it as is; (b) make a fresh Sven-authored commit with the same tree on a new branch, re-run the workflow on it, and pin that. Recommend (b). No branch was rewritten.
2. **Palomar mechanical preflight.** Palomar's agent protocol (https://submit.palomar-registry.org/llms.txt) asks for a `mode: full` run of `PalomarRegistry/PalomarSubmission/.github/workflows/submission.yml` on the exact commit with `comparator_config_path: comparator-fc460.json` before `POST /api/submit`. Not run yet. Our own CI is not equivalent.
3. **Source preflight.** The snapshot has 12 Lean files, all with `module`, the largest 687 lines; the challenge is 72 lines. Within Palomar's limits as far as checked here.
4. **Wording.** Approve the title and abstract above. No novelty, priority or "solved the problem" wording is used, by design.
5. **MSC.** Keep 11A05, 11N37, 68V15, or add 11B83.

## Credits and background

- Problem: Erdős [Er77c] p. 64; Erdős and Graham [ErGr80] p. 91; T. F. Bloom, Erdős Problem #460, https://www.erdosproblems.com/460.
- Formal statement and definitions: Formal Conjectures, `FormalConjectures/ErdosProblems/460.lean` (added in google-deepmind/formal-conjectures#7019), Apache-2.0.
- Background only, not used in the proof: P. Chojecki, *Erdős 460 v2 note*, https://www.ulam.ai/research/erdos-460-v2.pdf (rough/proper split; forced-rough lower bound; mean order ≫ log log n of the rough sum).
- Elementary mean bound: [Svyable/erdos-460 #124](https://github.com/Svyable/erdos-460/pull/124).
- AI-assisted work (ChatGPT, Claude) under Sven Hardy Benson's direction, as recorded in `formalization.yaml`.
- See `PRIOR-WORK.md` for the prior-work search.
