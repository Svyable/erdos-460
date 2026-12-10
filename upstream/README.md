# Erdős 460: formal-conjectures-style statement (prepare-only)

Status: **draft for human review; nothing has been submitted upstream.** No issue, PR, fork or
comment has been made on google-deepmind/formal-conjectures. This folder is not part of any Lake
library in this repository and is not imported by `Challenge`, `Solution` or any CI target.

`Erdos460.lean` states the four questions on [erdosproblems.com/460](https://www.erdosproblems.com/460)
in the current upstream style:

| Declaration | Source question |
| --- | --- |
| `erdos_460.parts.i` | does `∑_{0<a_i<n} 1/a_i → ∞` (main formulation, `a₀ = 0`, `a₁ = 1`) |
| `erdos_460.parts.ii` | the same sum restricted to `i` with `n - a_i` divisible by some prime `≤ a_i` |
| `erdos_460.parts.iii` | the sum over the complement of those `i` |
| `erdos_460.variants.erdos_graham` | the [ErGr80] formulation, which drops the test against `a₀` |

Each is `@[category research open, question, AMS 11]` with `sorry` as the only proof, as upstream
requires for open statements. Two `test` lemmas (`n = 6`) and one `API` lemma
(`properSum_add_roughSum`) have real proofs.

## Duplicate check (read-only, 2026-12-07)

- `google-deepmind/formal-conjectures` main (`599cfdf`): no `ErdosProblems/460.lean`.
- **Open upstream PR [#7019](https://github.com/google-deepmind/formal-conjectures/pull/7019)**
  ("add truncated questions for problem 460", author AItoBit, opened 2026-10-09, last updated
  2026-12-01) already adds `FormalConjectures/ErdosProblems/460.lean` with the same four
  questions. Its head is `facea79ed7b6d08ea71e723606915f8134bd70be`.
- That file states each question as `answer(sorry) ↔ Tendsto …`. Upstream's
  `FormalConjecturesUtil/Deprecated/Answer.lean` says "no problem file uses `answer( )` any more"
  (deprecated since 2026-10-15), and the current `STATEMENTS.md` asks yes-or-no questions to state
  the proposition itself. In a local compile against the checkout at `e1528c8` the `answer(sorry)`
  lines fail to parse (`unexpected token '('; expected ':=', 'where' or '|'`). Its CI result may
  predate that deprecation; I did not check.
- No upstream issue for Erdős 460 was found by `gh search issues`.

So a new PR would duplicate #7019. The useful upstream action is probably a review of #7019 that
points out the deprecated `answer(...)` syntax; whether to do that, and how, is the user's decision.

## Compile and axiom check (done on the box)

Against `fc-repo` at `e1528c8` (Lean `v4.33.1`; `lean-toolchain`, `lake-manifest.json` and
`lakefile.toml` are identical to upstream main `599cfdf`):
`lake env lean upstream/Erdos460.lean` gives only the four expected `declaration uses sorry`
warnings. `#print axioms` for `properSum_add_roughSum`, `terms_true_six` and `terms_false_six`
prints only `propext`, `Classical.choice`, `Quot.sound`. Not run: upstream's linters and the
`--wfail` scoped build.

Cross-check: for every `n ≤ 60`, `terms true n` and `terms false n` evaluated by Lean equal an
independent Python implementation of the problem's definition (no `n`-truncation of the scan other
than `a < n + 5`). This is a finite sanity check, not a proof of equivalence.

## Faithfulness notes for a reviewer

1. The sum is truncated to `0 < a_i < n`, as on the problem page. The page says the original
   sources omit this restriction and that without it the sum is infinite; the draft follows the
   page's displayed question.
2. `a₁ = 1` is inserted unconditionally (it passes every gcd test anyway). The scan only visits
   candidates below `n`; later candidates cannot affect the truncated sum.
3. `includeZero = true` tests each candidate against `a₀ = 0`, that is `gcd(n - a, n) = 1`.
   `includeZero = false` is the [ErGr80] reading (`a₀ = n`, tests for `1 ≤ i < k` only), as the page
   describes it.
4. "Proper" is `∃ p prime, p ≤ a ∧ p ∣ n - a`, following the page. The page writes `a_j` in the
   restriction where `a_i` is meant; the draft reads it as the term's own index.
5. Natural subtraction `n - a` is safe: every `a` and `b` involved is at most `n - 1`.
6. Questions are tagged `question` and stated as propositions, with no `answer(...)`, per the
   current `STATEMENTS.md`.
7. The reference list gives only what the problem page lists (`[Er77c, p.64]`, `[ErGr80, p.91]`).
   Full bibliographic entries must be copied from the page's reference list before submission; none
   is invented here.
8. The recursion has the same shape as the one in #7019, which I read before writing this file.
   Any recursion implementing the definition is bound to look alike.

## Upstream readiness checklist

- [ ] Google CLA signed by the submitting human (not verified from here).
- [x] Prepared on a branch authored by Sven Benson with the noreply address, no AI co-author trailer.
- [ ] PR description to disclose AI assistance.
- [ ] Human has read the faithfulness notes above.
- [ ] Decision on #7019: review it, coordinate with its author, or submit separately.
- [ ] Upstream linters and the scoped `--wfail` build run on a current upstream checkout.
- [ ] Full references copied from the problem page.

Nothing in this folder claims a solution of any part of Erdős 460.
