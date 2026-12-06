# 7. Proposed repairs (clearly marked; none are applied to the research notes)

**R1 (status text, after CI passes).** Proposed README/PR wording: "The uniform 42N proper mean
bound (ElementaryProper §1) is mechanised Mathlib-only as `Erdos460.Mean42.proper_mean_le_42`,
for arbitrary admissible families, standard axioms only (branch `review/lamport-audit-pr3`)."
Do not use this wording until a GitHub CI run has built `Mean42` and audited it.

**R2 (notation).** Add one table to the README:
`zero-included (Er77c) = b:true = c:0 = s:2`; `no-zero (ErGr80) = b:false = c:1 = s:0`.

**R3 (C4 labelling).** In ZeroLiminf.md, say that the rate (1+log log y)/log y is "conditional
on the classical uniform bound Φ(x,y) ≪ x/log y and Mertens", and point to
ElementaryZeroLiminf.md for the unconditional qualitative statement.

**R4 (route to formalising (★)).** Generalise `level_sum_le` from k(P⁻(m)) to f(k(P⁻(m))) for
any nondecreasing f : ℕ → ℕ with f(0) = 0 and increments ≤ 1. Do this by summation by parts over
the same `tail_count` bounds; the tail-sum identity in `level_sum_le` already does this for f = id.
Then (★) needs only: the far bound with 2^{f(k)} in place of 4^k (`far_levels` generalises
verbatim), the low-level tail ≤ 2^(2^L)/D (it reuses `minFac_injOn`), and real-analysis limits.
Proposed statement (NOT compiled):
```
theorem tail_L1 : ∀ ε > 0, ∃ D, ∀ᶠ N in atTop, ∀ A, (∀ n, Admissible n (A n)) →
  (∑ n ∈ Icc 1 N, (properWeight n (A n) - properWeightLE D n (A n))) ≤ ε * N
```

**R5 (CI).** Add the following to `.github/workflows/lean.yml`. The box token lacks the `workflow`
scope, so the repo owner has to apply it:
```yaml
      - name: Build elementary 42N mean bound
        run: lake build Mean42
      - name: Audit 42N axioms
        run: |
          set -o pipefail
          lake env lean Mean42Audit.lean | tee audit42.log
          python3 - <<'PY'
          import re
          s = open("audit42.log").read()
          rows = re.findall(r"depends on axioms: \[([^\]]*)\]", s)
          assert len(rows) == 16, s
          for row in rows:
              assert {x.strip() for x in row.split(",")} <= {"propext","Classical.choice","Quot.sound"}, row
          PY
```

# 8. Most promising next step toward a genuinely new result

**Target (open in this repo; novelty NOT checked): almost-all divergence of the FULL truncated
sum.** For both conventions and every T, the set {n : S_b(n) ≤ T} has natural density 0. That
is, the original #460 sum tends to ∞ along a set of n of density one.

Reduction. Steps 1–4 are short and checked here; they are not yet written as a note and are not
formalised.
1. Rough translates are always selected, in both conventions (Lean `rough_forced`). So
   S_b(n) ≥ R(n) := Σ_{a<n, P⁻(n−a)>a} 1/a, which is Chojecki's f(n).
2. For n > D, R(n) ≥ R_D(n) := Σ_{a≤D} (1/a)·1[n−a has no prime ≤ a], and R_D is periodic mod D#.
3. Therefore upper-density{S_b ≤ T} ≤ Pr(R_D(X) ≤ T) for every D, with X Haar on Ẑ.
4. So it suffices that R_D → ∞ in probability. By Chebyshev, it is enough that
   Var(R_D) = o((E R_D)²), since E R_D ≍ log log D → ∞.
5. **The open step:** a pair-correlation bound for I_a = 1[X−a is a-rough]. The joint local
   factors are exactly the one-offset and two-offset counts already isolated in SieveCounts.lean,
   with q/(q−1) when q | (a′−a) and (1−2/q)/(1−1/q)² otherwise. One needs averages of the
   resulting singular-series-type products over a′−a to be 1 + o(1) in a weighted sense.
   Numerically Var(R_D) ≈ 0.060 for every D from 10 to 10^6 (06-NUMERICS.md), which suggests
   Var(R_D) = O(1). That is far stronger than needed.

Why this route: it attacks the actual #460 sum rather than the proper-only part, and it uses
only finite CRT. It reuses the repo's second-moment infrastructure (NoAtomAtZero.md, SieveCounts.lean).
Step 4's sufficiency argument is elementary. Before writing it up, check the forum thread and the
January 2026 ulam.ai note for an existing almost-all result; this review did not.
