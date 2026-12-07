module

public import TauCeti.NumberTheory.SelbergSieve
public import TauCeti.NumberTheory.SelbergSieve.Bounds

/-!
# Tau Ceti Selberg upper-sieve interface for Erdős 460

Tau Ceti `v4.36.0` (`d91980bdc255e6e50506be147ad9bcb88eb9fcc0`) shares the root Mathlib pin
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`; its `SelbergSieve` and `SelbergSieve.Bounds` modules
are unchanged in `v4.37.0-rc1`. This file only restates released upper-bound
declarations with the finite normalizer explicit. It is a reusable interface,
not a lower sieve and not progress on pointwise divergence. It is not imported by
`Solution` or `Challenge`.

AI-assisted development; the sieve machinery is Tau Ceti's (adapted there from PNT+).
-/

@[expose] public section

theorem erdos460_selberg_upper (s : BoundingSieve) {z : ℝ} (hz : 1 ≤ z) :
    s.siftedSum ≤ s.totalMass / s.truncatedSelbergSum z +
      s.errSum (BoundingSieve.lambdaSquared (s.selbergWeights z)) := by
  exact s.siftedSum_le_totalMass_div_truncatedSelbergSum_add_errSum hz

/-- Unit weights and reciprocal local density on a finite set of labels. -/
noncomputable def reciprocalUnitSieve (A : Finset ℕ) (P : ℕ)
    (hP : Squarefree P) : BoundingSieve where
  support := A
  prodPrimes := P
  prodPrimes_squarefree := hP
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  totalMass := (A.card : ℝ)
  nu := ⟨fun n => (n : ℝ)⁻¹, by simp⟩
  nu_mult := ⟨by simp, by intro a b _; simp [Nat.cast_mul, mul_comm]⟩
  nu_pos_of_prime := by intro p hp _; exact inv_pos.mpr (Nat.cast_pos.mpr hp.pos)
  nu_lt_one_of_prime := by
    intro p hp _
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)

theorem erdos460_log_upper (s : BoundingSieve) {z : ℝ} (hz : 1 < z)
    (hMass : 0 ≤ s.totalMass)
    (hP : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ z → p ∣ s.prodPrimes)
    (hnu : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ z → (p : ℝ)⁻¹ ≤ s.nu p) :
    s.siftedSum ≤ s.totalMass / Real.log z +
      s.errSum (BoundingSieve.lambdaSquared (s.selbergWeights z)) := by
  have hG : Real.log z ≤ s.truncatedSelbergSum z := by
    simpa only [BoundingSieve.truncatedSelbergSum_def] using
      s.log_le_sum_selbergTerms z (zero_le_one.trans hz.le) hP hnu
  exact (erdos460_selberg_upper s hz.le).trans
    (add_le_add_left (div_le_div_of_nonneg_left hMass (Real.log_pos hz) hG) _)

theorem reciprocalUnitSieve_log_upper (A : Finset ℕ) (P : ℕ) (hP : Squarefree P)
    {z : ℝ} (hz : 1 < z)
    (hSupport : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ z → p ∣ P) :
    let s := reciprocalUnitSieve A P hP
    s.siftedSum ≤ (A.card : ℝ) / Real.log z +
      s.errSum (BoundingSieve.lambdaSquared (s.selbergWeights z)) := by
  exact erdos460_log_upper (reciprocalUnitSieve A P hP) hz
    (Nat.cast_nonneg _) hSupport (fun _ _ _ => le_rfl)
