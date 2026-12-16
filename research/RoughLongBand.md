# Long-band cutoff for the rough sum (Erdős #460(iii)), reduction only

Stacked on research/RoughDyadicMass.lean (PR #271). This is a reduction.
It does **not** prove or refute (iii).

## Statement proved

For every fixed 0 < ε ≤ 1 and either greedy convention b,

    ProblemSpec.RoughDiverges b  ↔  shortWeight ε n → ∞,

where shortWeight ε n = Σ 1/(n−m) over m ∈ roughSet n with offset n−m < n^ε
(real rpow). The complementary long part satisfies

    0 ≤ longWeight ε n ≤ C · (1 + log(1/ε))   for all n,

with one absolute constant C (Lean: longWeight_le). So (iii) is
equivalent to divergence of the rough sum restricted to offsets below n^ε.

## Lemma map (research/RoughLongBand.lean)

| Step | Lean name | Content |
|---|---|---|
| L1 | rough_not_dvd | m ∈ roughSet n, z ≤ n−m, p prime, p ≤ z ⇒ p ∤ m |
| L1 | shellCount_le_sifted | shellCount n k ≤ #(sifted [L, L+2^(k+1)] at level z), any z ≤ 2^k |
| L1 | shellCount_le_pow | shellCount n k ≤ 2^k (trivial bound, used for finitely many short shells) |
| L2 | siftedInterval_card_le | #{m ∈ [L, L+Y] : no prime ≤ z divides m} ≤ 2Y/log z + 5z(1+log z)^3 (L, Y ≥ 1, z > 1) |
| L3 | mainTerm_ge | Selberg normaliser of the interval sieve ≥ (log z)/2 |
| L4 | shell_weight_le | ∃ C > 0, k₀ ≥ 1, ∀ n, ∀ k ≥ k₀: shellCount n k / 2^k ≤ C/k (C = 8/log 2 + 1) |
| L5 | sum_inv_Icc_le | Σ_{k=a}^{b} 1/k ≤ 1 + log(b/a) for 1 ≤ a ≤ b |
| L5 | band_sum_le | Σ over long shells with k ≥ a₀ of 1/k ≤ 1 + log 2 + log(1/ε), uniformly in n |
| L6 | forcedWeight_split, longWeight_le_shells, longWeight_le | forcedWeight = short + long; long ≤ Σ_{long shells} shellCount/2^k ≤ C(1+log(1/ε)) |
| L6 | roughDiverges_iff_short | RoughDiverges b ↔ Tendsto (shortWeight ε) atTop atTop |

L4 uses sieving level z = e^t with t = k·log 2/2, i.e. z = 2^(k/2) ≤ 2^k.
The main term gives 8/(k log 2); the error 5z(1+log z)^3/2^k is beaten by
1/k for k ≥ k₀ via tendsto_pow_mul_exp_neg_atTop_nhds_zero (k₀ is not explicit).

"Long shells" (longShells ε n) are the k ≤ log₂ n with ε·log₂ n < k+1.
Every offset d ≥ n^ε lies in such a shell, since 2^(k+1) > d ≥ n^ε ≥ 2^(ε log₂ n).

## Sieve source (reused, not re-proved)

L2 and L3 are restatements of results in the PrimeNumberTheoremAnd project,
which is already a pinned dependency of this repo:

- repo: AlexKontorovich/PrimeNumberTheoremAnd, rev
  b47896b36cc6e36559189281330930ecf25fae7a (lake-manifest pin)
- file: PrimeNumberTheoremAnd/BrunTitchmarsh.lean (Arend Mellendijk, Apache 2.0)
- declarations used: BrunTitchmarsh.siftedSum_eq_card,
  BrunTitchmarsh.siftedSum_le, BrunTitchmarsh.boudingSum_ge
  (Selberg upper-bound sieve in PrimeNumberTheoremAnd/Mathlib/NumberTheory/Sieve/).

No code was vendored or modified. The Tau Ceti SelbergSieve interface already in
TauCetiSelberg.lean was not needed.

## Status

All declarations above: no sorry, no admit, no new axioms;
#print axioms on every main lemma shows only propext, Classical.choice, Quot.sound.
Checked locally with lake env lean -DwarningAsError=true research/RoughLongBand.lean
and lake build RoughLongBand. See the PR for the CI status.

## Not proved / caveats

- The constants are not optimised and k₀ is ineffective (comes from a limit).
- Nothing here gives a lower bound on shortWeight. The open content of (iii)
  is entirely the short range a < n^ε, where single bands can be emptied
  completely (Jacobsthal-type coverings); see PR #271's md.

## Replay

    lake exe cache get
    lake build RoughLongBand
    lake env lean -DwarningAsError=true research/RoughLongBand.lean

The lakefile gains a lean_lib RoughLongBand (srcDir research, roots
RoughDyadicMass and RoughLongBand) so the module is a lake target.
A CI workflow is staged at ci-pending/rough-long-band.yml; it must be moved
into .github/workflows/ by someone with workflow scope.
