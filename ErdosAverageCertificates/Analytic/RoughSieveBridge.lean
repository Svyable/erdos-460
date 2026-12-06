module
public import ErdosAverageCertificates.Analytic.LongIntervalTwoClassSieve
public import ErdosAverageCertificates.Analytic.RoughRecursion

@[expose] public section


/-!
# One-class sieve realization of the rough-number count

The long-interval sieve uses integer intervals and forbidden residue systems,
whereas the paper's rough-number function is a natural-number count with the
special convention that `1` is rough at every cutoff.  This module proves the
two finite objects are exactly identical, including endpoints and the element
`1`.  It lets a single large-parameter beta-sieve theorem supply the rough
number asymptotic as well as the two-class estimates.
-/

namespace ErdosAverageCertificates

noncomputable section

/-- The one-class local sieve system forbidding only zero modulo every prime. -/
def zeroForbiddenResidues (_p : ℕ) : Finset ℕ := {0}

@[simp]
theorem mem_zeroForbiddenResidues {p r : ℕ} :
    r ∈ zeroForbiddenResidues p ↔ r = 0 := by
  simp [zeroForbiddenResidues]

/-- The singleton-zero system is canonical on every set of positive moduli. -/
theorem zeroForbiddenResidues_canonical {P : Finset ℕ}
    (hpos : ∀ p ∈ P, 0 < p) :
    IsCanonicalResidueSystem P zeroForbiddenResidues := by
  intro p hp r hr
  have hr0 : r = 0 := mem_zeroForbiddenResidues.mp hr
  subst r
  exact Finset.mem_range.mpr (hpos p hp)

/-- In particular, singleton zero is a canonical residue system at primes. -/
theorem zeroForbiddenResidues_primesUpTo_canonical (y : ℕ) :
    IsCanonicalResidueSystem (primesUpTo y) zeroForbiddenResidues := by
  apply zeroForbiddenResidues_canonical
  intro p hp
  exact (mem_primesUpTo.mp hp).1.pos

/-- Avoiding zero modulo the primes in `P` is exactly avoiding divisibility by
those primes. -/
theorem avoidsZeroForbidden_natCast_iff {P : Finset ℕ} {m : ℕ} :
    AvoidsLongForbidden P zeroForbiddenResidues (m : ℤ) ↔
      ∀ p ∈ P, ¬p ∣ m := by
  constructor
  · intro h p hp hpm
    exact h p hp 0 (by simp [zeroForbiddenResidues])
      (Int.natCast_modEq_iff.mpr (Nat.modEq_zero_iff_dvd.mpr hpm))
  · intro h p hp r hr hcong
    have hr0 : r = 0 := mem_zeroForbiddenResidues.mp hr
    subst r
    exact h p hp (Nat.modEq_zero_iff_dvd.mp
      (Int.natCast_modEq_iff.mp hcong))

/-- The paper's roughness predicate is exactly the one-class local sieve
predicate for all natural numbers.  The `m=1` convention is handled on both
sides rather than delegated to `Nat.minFac`. -/
theorem isRough_iff_avoidsZeroForbidden {m y : ℕ} :
    IsRough m y ↔
      AvoidsLongForbidden (primesUpTo y) zeroForbiddenResidues (m : ℤ) := by
  rw [avoidsZeroForbidden_natCast_iff]
  constructor
  · intro hm p hpP hpm
    have hp' := mem_primesUpTo.mp hpP
    rcases hm with rfl | hm
    · exact hp'.1.not_dvd_one hpm
    · exact (not_lt_of_ge hp'.2) (hm p hp'.1 hpm)
  · intro hav
    by_cases hm1 : m = 1
    · exact Or.inl hm1
    · right
      intro p hp hpm
      by_contra hyp
      have hpy : p ≤ y := Nat.le_of_not_gt hyp
      exact hav p (mem_primesUpTo.mpr ⟨hp, hpy⟩) hpm

/-- Casting the finite rough set to integers gives exactly the direct sifted
interval `[1,1+x)`. -/
theorem roughSet_cast_image_eq_direct (x y : ℕ) :
    (roughSet x y).image (fun m : ℕ ↦ (m : ℤ)) =
      directLongSiftedInterval 1 x (primesUpTo y) zeroForbiddenResidues := by
  classical
  ext z
  constructor
  · intro hz
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hz
    have hm' := mem_roughSet.mp hm
    rw [mem_directLongSiftedInterval]
    refine ⟨by exact_mod_cast hm'.1, ?_, ?_⟩
    · exact_mod_cast (show m < 1 + x by omega)
    · exact isRough_iff_avoidsZeroForbidden.mp hm'.2.2
  · intro hz
    have hz' := mem_directLongSiftedInterval.mp hz
    have hz0 : 0 ≤ z := by omega
    let m : ℕ := z.toNat
    have hmcast : (m : ℤ) = z := Int.toNat_of_nonneg hz0
    apply Finset.mem_image.mpr
    refine ⟨m, ?_, hmcast⟩
    rw [mem_roughSet]
    refine ⟨?_, ?_, ?_⟩
    · have hmLower : (1 : ℤ) ≤ (m : ℤ) := by
        rw [hmcast]
        exact hz'.1
      exact_mod_cast hmLower
    · have hzUpper : z ≤ (x : ℤ) := by
        omega
      exact_mod_cast (hmcast ▸ hzUpper)
    · apply isRough_iff_avoidsZeroForbidden.mpr
      simpa only [hmcast] using hz'.2.2

/-- Exact cardinal bridge from the project's rough-number count to the
one-class long-interval sifted set. -/
theorem roughCount_eq_card_directLongSiftedInterval (x y : ℕ) :
    roughCount x y =
      (directLongSiftedInterval 1 x (primesUpTo y)
        zeroForbiddenResidues).card := by
  rw [roughCount_eq_card, ← roughSet_cast_image_eq_direct]
  exact (Finset.card_image_of_injective _ Int.ofNat_injective).symm

/-- The one-class local Euler product is the project's exact Mertens product. -/
theorem oneClass_longSieveDensityQ_eq (y : ℕ) :
    ((longSieveDensityQ (primesUpTo y) zeroForbiddenResidues : ℚ) : ℝ) =
      primeMertensProduct y := by
  unfold longSieveDensityQ primeMertensProduct zeroForbiddenResidues
  push_cast
  simp only [Finset.card_singleton, Nat.cast_one]

end

end ErdosAverageCertificates
