# Draft Formal Conjectures PR: mark Erdős 460(ii) solved (negative)

Status: **draft only.** Nothing has been forked, opened or commented on in google-deepmind/formal-conjectures. Prerequisites before the user opens anything:

1. The Palomar entry exists. FC requires every new `formal_proof` link on a `research solved` statement to be a Palomar URL (CONTRIBUTING.md "The `@[formal_proof]` attribute"; PROOFS.md "Check proof claims"). Replace `PALOMAR-YYYY-MM-DD-NNNNNN` below with the real ID.
2. Google CLA signed for the account that opens the PR.
3. FC's process asks for an issue before a PR. [#741](https://github.com/google-deepmind/formal-conjectures/issues/741) (open) already covers Erdős 460; reference it rather than opening a new one, unless the user prefers a fresh issue.
4. Build check: this diff was **not compiled locally** (no FC Mathlib build on the box). Before opening, run `lake build FormalConjectures.ErdosProblems.«460»` with warnings as errors on FC's pinned toolchain, or rely on FC CI and say so.

## FC conventions applied

- Yes/no questions keep `@[question]`; once answered, "keep the tag and state what holds: `P` if the answer is yes, `¬ P` if the answer is no" (CONTRIBUTING.md, style guidelines). FC 460 does not use `answer(...)`, so no `answer(False) ↔` form; precedents: `Erdos573.erdos_573`, `Erdos1092.f_asymptotic_2` (both `research solved, question` with `¬ …` and a Palomar `formal_proof`).
- `category research open` → `category research solved`.
- `formal_proof using lean4 at "https://palomar-registry.org/entry.html?id=…&version=1"` (URL shape required by FC's linter; `version=1` as in 573 and 1042).
- The statement keeps `by sorry`; FC does not host long proofs.
- Parts (i), (iii), the Erdős–Graham variant and the two `test` lemmas are untouched.

## Exact diff (against FC main 3bc39c3ca064f803f3c959ece04039846e6b3b33)

```diff
diff --git a/FormalConjectures/ErdosProblems/460.lean b/FormalConjectures/ErdosProblems/460.lean
index 51ff60f..92715b1 100644
--- a/FormalConjectures/ErdosProblems/460.lean
+++ b/FormalConjectures/ErdosProblems/460.lean
@@ -26,6 +26,8 @@ public import FormalConjecturesUtil
   Number theory day (1977), 43–72, p. 64.
 - [ErGr80] Erdős, P. and Graham, R., *Old and new problems and results in combinatorial
   number theory*. Monographies de L'Enseignement Mathematique (1980), p. 91.
+- [Be26] Benson, S. H., *Erdős 460(ii): Nondivergence of the proper-only reciprocal sum*,
+  Lean 4 formalization, Palomar entry PALOMAR-YYYY-MM-DD-NNNNNN (2026).
 -/
 
 @[expose] public section
@@ -75,9 +77,15 @@ $a_1=1$ is inserted unconditionally; subsequent candidates must pass the gcd tes
 theorem erdos_460.parts.i : Filter.Tendsto (totalSum true) Filter.atTop Filter.atTop := by sorry
 
 /-- Does the sum restricted to those $a_i$ for which $n-a_i$ is divisible by some
-prime $\leq a_i$ tend to infinity as $n\to\infty$? -/
-@[category research open, AMS 11, question]
-theorem erdos_460.parts.ii : Filter.Tendsto (properSum true) Filter.atTop Filter.atTop := by sorry
+prime $\leq a_i$ tend to infinity as $n\to\infty$?
+
+No, in this formulation: [Be26] shows that every dyadic interval $(m, 2m]$ contains an $n$
+whose restricted sum is at most $84$. -/
+@[category research solved, AMS 11, question,
+  formal_proof using lean4 at
+    "https://palomar-registry.org/entry.html?id=PALOMAR-YYYY-MM-DD-NNNNNN&version=1"]
+theorem erdos_460.parts.ii :
+    ¬ Filter.Tendsto (properSum true) Filter.atTop Filter.atTop := by sorry
 
 /-- Does the complementary reciprocal subsum tend to infinity as $n\to\infty$? -/
 @[category research open, AMS 11, question]
```

Generated with `git diff` on a local clone of FC main 3bc39c3 (also saved as `fc-460-parts-ii.patch`; applies with `git apply`). The clone was reset afterwards; nothing was pushed upstream.

## Faithfulness notes for the reviewer

- The linked theorem `FCReference.Erdos460.erdos_460_parts_ii_neg` is literally `¬ Filter.Tendsto (properSum true) Filter.atTop Filter.atTop`, where `greedyPrefix`, `selected`, `Proper` and `properSum` are copied byte for byte from this file (checked against 3bc39c3) into a fresh namespace. Comparator checks the definitions and the statement against a Mathlib-only challenge file.
- Axioms: `propext`, `Classical.choice`, `Quot.sound` only (CI audit and Comparator with nanoda and con-ron).
- The proof also covers `properSum false` (no gcd test against 0), but FC has no statement for the proper-only sum in that convention, so nothing else changes.
- erdosproblems.com notes the original wording is ambiguous. This PR changes only FC's formal statement, which already fixes one reading.

## PR text

**Title:** feat(ErdosProblems/460): mark part (ii) solved in the negative

**Body:**

> Erdős 460 part (ii) asks whether the truncated reciprocal sum restricted to proper terms (some prime $p \le a$ divides $n-a$) tends to infinity. This PR records a negative answer for the FC formulation. It changes `erdos_460.parts.ii` to `¬ Filter.Tendsto (properSum true) atTop atTop`, retags it `research solved`, keeps `question`, and adds a Palomar `formal_proof` link.
>
> The linked Lean 4 proof (Palomar entry PALOMAR-YYYY-MM-DD-NNNNNN, repository Svyable/erdos-460 at commit `<pinned SHA>`) proves exactly this statement. The definitions are copied verbatim from this file into a separate namespace and checked by Comparator, using only `propext`, `Classical.choice` and `Quot.sound`. It also shows that every dyadic interval $(m,2m]$ contains an $n$ with proper sum at most $84$.
>
> Parts (i) and (iii) and the Erdős–Graham variant are unchanged and remain open. The result is self-assessed and has not been refereed.
>
> Related: #741, #7019.
>
> AI disclosure: the proof and this PR were prepared with AI assistance (ChatGPT, Claude) under my direction. I reviewed the statement change and the faithfulness of the linked theorem.

## Upstream-readiness checklist

- [ ] Palomar entry registered; placeholder replaced in both places
- [ ] CLA signed
- [ ] Local or CI build of `FormalConjectures.ErdosProblems.«460»` passes with no warnings
- [ ] Commit authored by Sven Benson, no AI co-author trailers
- [ ] User reviewed the faithfulness notes and the AI disclosure
- [ ] User opens the fork and PR themselves (ProofBot keeps google-deepmind repos read-only)
