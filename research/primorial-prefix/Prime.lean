import Supply

namespace PrimeCapacity

/-- Every integer at least two has an atomic divisor, with no library
prime-factorization assumptions. -/
theorem atomic_factor_exists (m : Nat) (hm : 2 ≤ m) :
    ∃ p : Nat, Atomic p ∧ p ∣ m ∧ p ≤ m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hatomic : Atomic m
    · exact ⟨m, hatomic, Nat.dvd_refl _, Nat.le_refl _⟩
    · have hnon : ¬ ∀ g : Nat, 2 ≤ g → g ∣ m → g = m := by
        intro h
        exact hatomic ⟨hm,h⟩
      have hex : ∃ d : Nat, 2 ≤ d ∧ d ∣ m ∧ d ≠ m := by
        apply Classical.byContradiction
        intro hn
        apply hnon
        intro g hg hdiv
        apply Classical.byContradiction
        intro hne
        exact hn ⟨g,hg,hdiv,hne⟩
      obtain ⟨d,hd,hdiv,hne⟩ := hex
      have hle : d ≤ m := Nat.le_of_dvd (by omega) hdiv
      have hlt : d < m := by omega
      obtain ⟨p,hp,hpd,hple⟩ := ih d hlt hd
      exact ⟨p,hp,Nat.dvd_trans hpd hdiv,Nat.le_trans hple hle⟩

/-- The core prime test is provably true of every atomic integer. -/
theorem atomic_primeTest (p : Nat) (hp : Atomic p) :
    CausalCut.primeTest p = true := by
  have hcond : ∀ d ∈ List.range p,
      d < 2 ∨ p % d ≠ 0 := by
    intro d hd
    by_cases hsmall : d < 2
    · exact Or.inl hsmall
    · right
      intro hmod
      have hdiv : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
      have heq := hp.2 d (by omega) hdiv
      have hlt := List.mem_range.mp hd
      omega
  have ht : (List.range p).all (fun d => d < 2 || p%d != 0) = true := by
    apply List.all_eq_true.mpr
    intro d hd
    have hh := hcond d hd
    simpa using hh
  simp [CausalCut.primeTest, hp.1, ht]

/-- Completeness of the finite trial-division test: no composite
integer passes primeTest. Together with atomic_primeTest, this makes
the executable primorial an exact product of atomic primes. -/
theorem primeTest_atomic (p : Nat)
    (ht : CausalCut.primeTest p = true) : Atomic p := by
  have htest : 2 ≤ p ∧
      (List.range p).all (fun d => d < 2 || p%d != 0) = true := by
    simpa only [CausalCut.primeTest, Bool.and_eq_true,
      decide_eq_true_eq] using ht
  refine ⟨htest.1, ?_⟩
  intro g hg hdiv
  have hle : g ≤ p := Nat.le_of_dvd (by omega) hdiv
  by_cases hlt : g < p
  · have htrial := List.all_eq_true.mp htest.2 g
      (List.mem_range.mpr hlt)
    have hzero : p%g = 0 := Nat.mod_eq_zero_of_dvd hdiv
    simp [show ¬ g < 2 by omega, hzero] at htrial
  · omega

theorem primeTest_iff_atomic (p : Nat) :
    CausalCut.primeTest p = true ↔ Atomic p :=
  ⟨primeTest_atomic p, atomic_primeTest p⟩

/-- Every entry of a finite product divides the product. -/
private theorem divisor_of_mem_product (xs : List Nat) (p : Nat)
    (hp : p ∈ xs) : p ∣ xs.prod := by
  induction xs with
  | nil => simp at hp
  | cons x xs ih =>
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · simp only [List.prod_cons]
      exact Nat.dvd_mul_right _ _
    · simp only [List.prod_cons]
      exact Nat.dvd_trans (ih hp)
        (Nat.dvd_mul_left xs.prod x)

/-- Every atomic factor p ≤ Y divides the exact executable primorial. -/
theorem atomic_divides_primorial (Y p : Nat)
    (hp : Atomic p) (hY : p ≤ Y) :
    p ∣ CausalCut.primorial Y := by
  unfold CausalCut.primorial
  apply divisor_of_mem_product
  apply List.mem_filter.mpr
  constructor
  · exact List.mem_range.mpr (by omega)
  · exact atomic_primeTest p hp

/-- A genuine primorial can never be coprime to an integer 2..Y:
some atomic factor of that integer divides the primorial. -/
theorem primorial_shared_factor (Y c : Nat)
    (hc : 2 ≤ c) (hY : c ≤ Y) :
    ∃ p : Nat, 2 ≤ p ∧ p ∣ c ∧ p ∣ CausalCut.primorial Y := by
  obtain ⟨p,hp,hpc,hple⟩ := atomic_factor_exists c hc
  exact ⟨p,hp.1,hpc,atomic_divides_primorial Y p hp (by omega)⟩

#print axioms atomic_factor_exists
#print axioms atomic_primeTest
#print axioms primeTest_atomic
#print axioms primeTest_iff_atomic
#print axioms atomic_divides_primorial
#print axioms primorial_shared_factor

end PrimeCapacity
