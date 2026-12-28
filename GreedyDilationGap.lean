module
public import Finite

@[expose] public section

/-!
# Pointwise selected-pair dilation obstruction

The finite greedy selection is not a stationary correlation process. For
an endpoint congruent to 1 modulo a factorial, the pair at offsets (1,2)
is selected, but every pair (1,1+p) with a prime p in the factorial is
rejected. Hence its prime-reciprocal-weighted squared discrepancy cannot
have an endpoint-uniform bound. This does not refute the averaged
conditional entropy mechanism, nor answer Erdős 460(i) or (iii).
-/

open scoped BigOperators
namespace Erdos460.GreedyDilationGap

/-- A forced rough positive offset is selected in either convention. -/
private theorem selected_of_rough {n a : ℕ} {A : Finset ℕ} {b : Bool}
    (hG : Greedy b n A) (ha : 0 < a) (han : a < n)
    (hr : Rough (n-a) a) : n-a ∈ A := by
  classical
  apply rough_forced hG
  unfold roughSet
  refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr (by omega), ?_⟩
  rw [show n-(n-a) = a by omega]
  exact hr

/-- The first two offsets survive, and every prime dilation of their
gap with prime at most D is blocked by offset one on the same endpoint. -/
theorem factorial_pair_gap {n D : ℕ} {b : Bool} {A : Finset ℕ}
    (hD : 2 ≤ D) (hn : D+1 < n) (hfac : D.factorial ∣ n-1)
    (hG : Greedy b n A) :
    n-1 ∈ A ∧ n-2 ∈ A ∧
      ∀ p : ℕ, p.Prime → p ≤ D → n-(1+p) ∉ A := by
  have h1 : n-1 ∈ A := selected_of_rough (a := 1) hG (by omega) (by omega)
    (Or.inr fun _ hp _ ↦ hp.two_le)
  have htwo : 2 ∣ n-1 := (Nat.dvd_factorial (by decide : 0 < 2) hD).trans hfac
  have h2 : n-2 ∈ A := by
    apply selected_of_rough (a := 2) hG (by omega) (by omega)
    right
    intro q hq hqd
    by_contra! hle
    have hqe : q = 2 := by have := hq.two_le; omega
    subst q
    have hd := Nat.dvd_sub htwo hqd
    rw [show n-1-(n-2) = 1 by omega] at hd
    exact (by decide : ¬ 2 ∣ 1) hd
  refine ⟨h1, h2, fun p hp hpD hm ↦ ?_⟩
  have hpn := (Nat.dvd_factorial hp.pos hpD).trans hfac
  have hpd : p ∣ n-(1+p) := by
    have hd := Nat.dvd_sub hpn (dvd_refl p)
    rwa [show n-1-p = n-(1+p) by omega] at hd
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hpd, hpn⟩)
    (hG.1.2 hm h1 (by have := hp.two_le; omega))

/-- Indicator of actual greedy selection in offset coordinates. -/
noncomputable def selectedValue (n : ℕ) (A : Finset ℕ) (a : ℕ) : ℝ :=
  if n-a ∈ A then 1 else 0

/-- Prime-reciprocal sum of squared pointwise pair discrepancies from
(1,2) to (1,1+p); not an averaged stationary correlation. -/
noncomputable def pairCharge (n : ℕ) (A : Finset ℕ) (P : Finset Nat.Primes) : ℝ :=
  ∑ p ∈ P, (1 / p : ℝ) *
    (selectedValue n A 1 * selectedValue n A 2 -
      selectedValue n A 1 * selectedValue n A (1+(p : ℕ)))^2

/-- The discrepancy achieves the entire prime harmonic tariff. -/
theorem exact_pair_charge {n D : ℕ} {b : Bool} {A : Finset ℕ}
    (hD : 2 ≤ D) (hn : D+1 < n) (hfac : D.factorial ∣ n-1)
    (hG : Greedy b n A) (P : Finset Nat.Primes)
    (hP : ∀ p ∈ P, (p : ℕ) ≤ D) :
    pairCharge n A P = ∑ p ∈ P, (1 / p : ℝ) := by
  obtain ⟨h1,h2,hp⟩ := factorial_pair_gap hD hn hfac hG
  unfold pairCharge
  apply Finset.sum_congr rfl
  intro p hpP
  have hblock := hp (p : ℕ) p.property (hP p hpP)
  simp [selectedValue, h1, h2, hblock]

/-- There is no endpoint-uniform entropy-style budget for this
pointwise dilation charge. Both greedy conventions have the same
witness endpoint; prime harmonic divergence supplies arbitrary C. -/
theorem unbounded_pointwise_charge (C : ℝ) (K : ℕ) :
    ∃ n : ℕ, ∃ P : Finset Nat.Primes, K ≤ n ∧
      (∀ p ∈ P, 1 + (p : ℕ) < n) ∧
      ∀ b : Bool, ∀ A : Finset ℕ, Greedy b n A → C < pairCharge n A P := by
  classical
  obtain ⟨P, hP⟩ : ∃ P : Finset Nat.Primes, C < ∑ p ∈ P, (1 / p : ℝ) := by
    by_contra! h
    exact Nat.Primes.not_summable_one_div
      (summable_of_sum_le (fun _ ↦ by positivity) h)
  let D := P.sup (fun p : Nat.Primes ↦ (p : ℕ)) + 2
  have hD : 2 ≤ D := by dsimp [D]; omega
  have hle (p : Nat.Primes) (hp : p ∈ P) : (p : ℕ) ≤ D := by
    have hs := Finset.le_sup (f := fun q : Nat.Primes ↦ (q : ℕ)) hp
    dsimp [D]
    omega
  let n := 1 + D.factorial * (K + D + 2)
  have hpos : 1 ≤ D.factorial := by have := Nat.factorial_pos D; omega
  have hmul : K+D+2 ≤ D.factorial * (K+D+2) := by
    simpa only [one_mul] using Nat.mul_le_mul_right (K+D+2) hpos
  have hn : D+1 < n := by dsimp [n]; omega
  have hnK : K ≤ n := by dsimp [n]; omega
  have hfac : D.factorial ∣ n-1 := by
    refine ⟨K+D+2, ?_⟩
    dsimp [n]
    omega
  refine ⟨n,P,hnK,fun p hp ↦ by have := hle p hp; omega,?_⟩
  intro b A hG
  rw [exact_pair_charge hD hn hfac hG P hle]
  exact hP

/-- Both first offsets are forced whenever the endpoint is odd. -/
theorem odd_first_two {n : ℕ} {b : Bool} {A : Finset ℕ}
    (hn : 2 < n) (hodd : n % 2 = 1) (hG : Greedy b n A) :
    n-1 ∈ A ∧ n-2 ∈ A := by
  refine ⟨selected_of_rough (a := 1) hG (by omega) (by omega)
    (Or.inr fun _ hp _ ↦ hp.two_le), ?_⟩
  apply selected_of_rough (a := 2) hG (by omega) hn
  right
  intro q hq hd
  by_contra! hle
  have hqe : q = 2 := by have := hq.two_le; omega
  subst q
  have hmod := Nat.mod_eq_zero_of_dvd hd
  omega

/-- A first small spent prime already blocks one whole prime residue class. -/
theorem class_one_block {n p : ℕ} {b : Bool} {A : Finset ℕ}
    (hmod : n % 6 = 5) (hp : 5 < p) (hpm : p % 3 = 1)
    (hn : 1+p < n) (hG : Greedy b n A) : n-(1+p) ∉ A := by
  intro hmem
  have hodd : n % 2 = 1 := by omega
  have h2 := (odd_first_two (by omega) hodd hG).2
  have hd : 3 ∣ n-(1+p) := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  have hd2 : 3 ∣ n-2 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨3, by decide, hd, hd2⟩)
    (hG.1.2 hmem h2 (by omega))

/-- The no-zero scan at an endpoint 3 modulo 30 has selected offset six.
Transfer the exact finite local computation via the native prime pattern. -/
theorem six_selected_class_two {n : ℕ} {A : Finset ℕ}
    (hn : 6 < n) (hmod : n % 30 = 3) (hG : Greedy false n A) :
    n-6 ∈ A := by
  have hn33 : 33 ≤ n := by omega
  obtain ⟨A0,hG0⟩ := greedy_exists false 33
  have h32 : 32 ∈ A0 := by
    simpa using (odd_first_two (n := 33) (by decide) (by decide) hG0).1
  have h27 : 27 ∈ A0 := by
    apply hG0.2.2 27 (by decide)
    · simp
    · intro t ht ht27
      have hti := Finset.mem_Ico.mp (hG0.1.1 ht)
      have hlo : 28 ≤ t := by omega
      have hhi : t ≤ 32 := by omega
      interval_cases t
      · exact False.elim ((by decide : ¬ Nat.Coprime 28 32)
          (hG0.1.2 ht h32 (by decide)))
      · decide
      · exact False.elim ((by decide : ¬ Nat.Coprime 30 32)
          (hG0.1.2 ht h32 (by decide)))
      · decide
      · decide
  let Q := n-33
  have hEq : 33+Q = n := by dsimp [Q]; omega
  have h30 : 30 ∣ Q := Nat.dvd_iff_mod_eq_zero.mpr (by dsimp [Q]; omega)
  have hQ : ∀ q : ℕ, q.Prime → q ≤ 6 → q ∣ Q := by
    intro q hq hq6
    have hq2 := hq.two_le
    have hq30 : q ∣ 30 := by
      interval_cases q <;> first | decide | norm_num at hq
    exact hq30.trans h30
  have hpat : ∀ q d : ℕ, q.Prime → q ≤ 6 → d ≤ 6 →
      (q ∣ 33-d ↔ q ∣ n-d) := by
    rw [← hEq]
    exact prime_pattern_add (n := 33) (D := 6) (by decide) hQ
  exact (greedy_offsets_of_pattern (D := 6) (by decide) hn hG0 hG hpat
    6 (by decide) (by decide)).mp h27

/-- The complementary prime residue class is blocked at n = 3 modulo 30:
initial zero in the anchored convention, or the selected offset six
in the unanchored convention. -/
theorem class_two_block {n p : ℕ} {b : Bool} {A : Finset ℕ}
    (hmod : n % 30 = 3) (hp : 5 < p) (hpm : p % 3 = 2)
    (hn : 1+p < n) (hG : Greedy b n A) : n-(1+p) ∉ A := by
  intro hm
  have hd : 3 ∣ n-(1+p) := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  cases b
  · have h6 := six_selected_class_two (by omega) hmod hG
    have hd6 : 3 ∣ n-6 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨3, by decide, hd, hd6⟩)
      (hG.1.2 hm h6 (by omega))
  · have hdn : 3 ∣ n := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    exact selected_avoids_prime_of_dvd_n hG hm (by decide : Nat.Prime 3) hdn hd

/-- At each of two low-modulus endpoint classes the relevant prime class
pays the full pointwise charge, for either actual scan convention. -/
theorem class_pair_charge {n : ℕ} {b : Bool} {A : Finset ℕ}
    (hn : 2 < n) (hG : Greedy b n A) (P : Finset Nat.Primes)
    (hP : ∀ p ∈ P, 5 < (p : ℕ) ∧ 1+(p : ℕ) < n)
    (hclass : (n % 6 = 5 ∧ ∀ p ∈ P, (p : ℕ) % 3 = 1) ∨
      (n % 30 = 3 ∧ ∀ p ∈ P, (p : ℕ) % 3 = 2)) :
    pairCharge n A P = ∑ p ∈ P, (1 / p : ℝ) := by
  have hodd : n % 2 = 1 := by rcases hclass with h | h <;> omega
  obtain ⟨h1,h2⟩ := odd_first_two hn hodd hG
  unfold pairCharge
  apply Finset.sum_congr rfl
  intro p hpP
  have hblock : n-(1+(p : ℕ)) ∉ A := by
    rcases hclass with h | h
    · exact class_one_block h.1 (hP p hpP).1 (h.2 p hpP) (hP p hpP).2 hG
    · exact class_two_block h.1 (hP p hpP).1 (h.2 p hpP) (hP p hpP).2 hG
  simp [selectedValue, h1, h2, hblock]

end Erdos460.GreedyDilationGap

#print axioms Erdos460.GreedyDilationGap.factorial_pair_gap
#print axioms Erdos460.GreedyDilationGap.exact_pair_charge
#print axioms Erdos460.GreedyDilationGap.unbounded_pointwise_charge

#print axioms Erdos460.GreedyDilationGap.odd_first_two
#print axioms Erdos460.GreedyDilationGap.class_one_block
#print axioms Erdos460.GreedyDilationGap.six_selected_class_two
#print axioms Erdos460.GreedyDilationGap.class_two_block
#print axioms Erdos460.GreedyDilationGap.class_pair_charge
