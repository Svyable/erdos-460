# Palomar registration package: Erdős 460(ii)

Status: **prepared, not submitted.** Nothing here has been sent to Palomar. The registry ID is not yet known; every place that needs it uses the placeholder `PALOMAR-YYYY-MM-DD-NNNNNN`.

Honest label: **Lean + CI-checked** (exact-head build, named axiom audit, Comparator with nanoda and con-ron). **Self-assessed, unrefereed.** It settles the Formal Conjectures reading of part (ii) only, in the negative. Parts (i), (iii) and the Erdős–Graham variant remain open.

## Registry fields

- **Title:** Erdős 460(ii): Nondivergence of the proper-only reciprocal sum
- **Author / responsible maintainer:** Sven Hardy Benson
- **arXiv subjects:** math.NT (primary)
- **MSC2020:** 11A05 (multiplicative structure; gcd), 11N37 (asymptotic results on arithmetic functions), 68V15 (theorem proving).
- **Licence:** MIT (project licence: root `LICENSE`, `formalization.yaml` `project.license`, SPDX headers on the proof modules). The copied Formal Conjectures definitions in `FC460Reference.lean`/`FC460Challenge.lean` retain Apache-2.0, recorded as the source licence in `formalization.yaml` with text in `LICENSES/Apache-2.0.txt`.
- **Repository:** https://github.com/Svyable/erdos-460
- **Revision to register:** `5f7c482b35809d8a544e7e65f3c7f34dd342ee48` (branch `palomar/erdos460-ii-svyable`, isolated snapshot; official Palomar full preflight passed on this exact revision — see verification record).
- **Comparator config:** `comparator-fc460.json`
- **Challenge module:** `FC460Challenge` (imports Mathlib only; three intentional statement holes)
- **Solution module:** `FC460Bridge` (does not import the challenge)
- **Metadata:** `formalization.yaml` (v0.4) at the pinned revision
- **Toolchain:** leanprover/lean4:v4.36.0, Mathlib pinned in `lake-manifest.json`
- **Permitted axioms:** `propext`, `Classical.choice`, `Quot.sound` (no `sorryAx`, no `native_decide` axioms)

## Abstract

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
| `7747793` | isolated snapshot, pre-licence-fix | [49726153826](https://github.com/Svyable/erdos-460/actions/runs/49726153826) (Palomar full preflight) | **failure at licence stage**: `project.license` declared `MIT AND Apache-2.0` while root `LICENSE` matches `MIT`; the verifier requires one SPDX identifier agreeing with the root licence file |
| `5f7c482` | **revision to register** (licence metadata fixed; no proof/statement change) | [49728346341](https://github.com/Svyable/erdos-460/actions/runs/49728346341) (Palomar full preflight, runner commit `631c834`, pipeline `371b102`) | **pass**: mechanical report `status: pass`, licence declared/detected `MIT`/`MIT`, Comparator accepted, con-ron and nanoda kernels accepted, no errors or warnings |

Each run builds `FC460Bridge` with warnings as errors, asserts that the five audited declarations depend only on the three permitted axioms, then runs Comparator with nanoda and con-ron.

## Before submitting

- The revised isolated snapshot is attributed to the Svyable GitHub account and preserves the proof tree, source notices, and AI-assistance credit. The previous snapshot and branch were not rewritten.
- The [Palomar full preflight workflow](https://github.com/Svyable/erdos-460/actions/workflows/palomar-460ii-full.yml?query=branch%3Apalomar%2Ferdos460-ii-preflight) is pinned in a separate [runner commit](https://github.com/Svyable/erdos-460/commit/631c834ea1de3e0b07a7017a04e54939a9d63bbe) and targets the exact submission SHA above; [run 49728346341](https://github.com/Svyable/erdos-460/actions/runs/49728346341) passed. The package is ready for Sven's submit decision; nothing has been submitted.
- Official registration remains outstanding. Add the issued ID to the FC patch and validate the patch on the upstream toolchain before opening a PR.

## Credits and background

- Problem: Erdős [Er77c] p. 64; Erdős and Graham [ErGr80] p. 91; T. F. Bloom, Erdős Problem #460, https://www.erdosproblems.com/460.
- Formal statement and definitions: Formal Conjectures, `FormalConjectures/ErdosProblems/460.lean` (added in google-deepmind/formal-conjectures#7019), Apache-2.0.
- Background only, not used in the proof: P. Chojecki, *Erdős 460 v2 note*, https://www.ulam.ai/research/erdos-460-v2.pdf (rough/proper split; forced-rough lower bound; mean order ≫ log log n of the rough sum).
- Elementary mean bound: [Svyable/erdos-460 #124](https://github.com/Svyable/erdos-460/pull/124).
- AI-assisted work (ChatGPT, Claude) under Sven Hardy Benson's direction, as recorded in `formalization.yaml`.
- See `PRIOR-WORK.md` for the prior-work search.
