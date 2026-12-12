import IntegerResidue
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Tactic.Linarith

namespace Erdos460.IntegerResidue
open Acquisition
open scoped BigOperators

theorem prime_iff_nat (p : ℕ) : Acquisition.Prime p ↔ Nat.Prime p := by
  rw [Nat.prime_def]
  unfold Acquisition.Prime
  constructor
  · rintro ⟨h,hp⟩; exact ⟨by omega,hp⟩
  · rintro ⟨h,hp⟩; exact ⟨by omega,hp⟩

noncomputable def realCost (n : ℕ) (S : ℕ → Prop) : ℝ := by
  classical
  exact ∑ d ∈ (Finset.range n).filter (fun d => 0 < d ∧ S d), 1 / (d : ℝ)

/-- Arbitrarily large finite prime reciprocal mass outside any fixed cutoff.
Only the classical Mathlib divergence theorem is used. -/
theorem prime_tail_supply (r : ℕ) (C : ℝ) :
    ∃ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p ∧ r < p) ∧
      C < ∑ p ∈ P, 1 / (p : ℝ) := by
  classical
  let f (p : ℕ) : ℝ := if Nat.Prime p ∧ r < p then 1 / (p : ℝ) else 0
  let g (p : ℕ) : ℝ := if Nat.Prime p ∧ p ≤ r then 1 / (p : ℝ) else 0
  have hg : Summable g := by
    apply summable_of_ne_finset_zero (s := Finset.range (r+1))
    intro p hp
    have hpr : ¬ p ≤ r := by
      intro h
      exact hp (Finset.mem_range.mpr (by omega))
    simp [g,hpr]
  have hf : ¬ Summable f := by
    intro h
    apply not_summable_one_div_on_primes
    apply (h.add hg).congr
    intro p
    by_cases hp : Nat.Prime p
    · by_cases hr : r < p
      · simp [f,g,hp,hr,show ¬ p ≤ r by omega]
      · simp [f,g,hp,hr,show p ≤ r by omega]
    · simp [f,g,hp]
  by_contra! H
  apply hf
  apply summable_of_sum_le (c := C)
  · intro p
    unfold f
    split_ifs <;> positivity
  · intro u
    let P := u.filter (fun p => Nat.Prime p ∧ r < p)
    have hP : ∀ p ∈ P, Nat.Prime p ∧ r < p :=
      fun p hp => (Finset.mem_filter.mp hp).2
    have h := H P hP
    rw [Finset.sum_filter] at h
    exact h

theorem finite_prime_transport {n : ℕ} {S : ℕ → Prop}
    (P : Finset ℕ) (off : ℕ → ℕ)
    (hi : Set.InjOn off (P : Set ℕ))
    (hmem : ∀ p ∈ P, 0 < off p ∧ off p < n ∧ S (off p)) :
    (∑ p ∈ P, 1 / (off p : ℝ)) ≤ realCost n S := by
  classical
  unfold realCost
  rw [← Finset.sum_image (f := fun d : ℕ => 1 / (d : ℝ)) hi]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro d hd
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hpos,hn,hs⟩ := hmem p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn,hpos,hs⟩
  · intro d _ _
    positivity

/-- Uniform threshold exclusion for every fixed positive residue r>=2.
This has no primorial or density assumption. -/
theorem positive_residue_escape (r : ℕ) (hr : 1 < r) (C : ℝ) :
    ∃ D : ℕ, ∀ n > D, ∀ S : ℕ → Prop,
      Greedy n S → PositiveAgreement n r D → C < realCost n S := by
  classical
  obtain ⟨P,hP,hmass⟩ := prime_tail_supply r (2*C)
  let D := r + P.sup id
  refine ⟨D,?_⟩
  intro n hn S hg hag
  have hbound (p : ℕ) (hp : p ∈ P) : r+p ≤ D := by
    have h := Finset.le_sup (f := id) hp
    dsimp [id] at h
    dsimp [D]
    omega
  have h := finite_prime_transport (n := n) (S := S) P (fun p => r+p)
    (by intro a ha b hb he; change r+a=r+b at he; omega) (by
      intro p hp
      have hle := hbound p hp
      have hpr := hP p hp
      exact ⟨by omega,by omega,positive_prime_offset hg hag hr
        ((prime_iff_nat p).mpr hpr.1) hpr.2 hle (by omega)⟩)
  have hcomp : (∑ p ∈ P, 1 / (p : ℝ)) ≤
      ∑ p ∈ P, (2 * (1 / ((r+p : ℕ) : ℝ))) := by
    apply Finset.sum_le_sum
    intro p hp
    have hrp := (hP p hp).2
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0<p by omega)
    have hrp' : (r : ℝ) ≤ p := by exact_mod_cast hrp.le
    push_cast
    have hd : 0 < (r : ℝ)+p := by positivity
    rw [show (2:ℝ)*(1/((r:ℝ)+p)) = 2/((r:ℝ)+p) by ring]
    exact (div_le_div_iff₀ hp0 hd).mpr (by linarith)
  rw [← Finset.mul_sum] at hcomp
  linarith

theorem negative_residue_escape (r : ℕ) (hr : 0 < r) (C : ℝ) :
    ∃ D : ℕ, ∀ n > D, ∀ S : ℕ → Prop,
      Greedy n S → NegativeAgreement n r D → C < realCost n S := by
  classical
  obtain ⟨P,hP,hmass⟩ := prime_tail_supply r C
  let D := P.sup id
  refine ⟨D,?_⟩
  intro n hn S hg hag
  have hbound (p : ℕ) (hp : p ∈ P) : p ≤ D := by
    exact Finset.le_sup (f := id) hp
  have h := finite_prime_transport (n := n) (S := S) P (fun p => p-r)
    (by intro a ha b hb he; change a-r=b-r at he; have := (hP a ha).2; have := (hP b hb).2; omega) (by
      intro p hp
      have hle := hbound p hp
      have hpr := hP p hp
      exact ⟨by omega,by omega,negative_prime_offset hg hag hr
        ((prime_iff_nat p).mpr hpr.1) hpr.2 (by omega) (by omega)⟩)
  have hcomp : (∑ p ∈ P, 1 / (p : ℝ)) ≤ ∑ p ∈ P, 1 / ((p-r : ℕ) : ℝ) := by
    apply Finset.sum_le_sum
    intro p hp
    have hpr := (hP p hp).2
    apply one_div_le_one_div_of_le
    · exact_mod_cast (show 0<p-r by omega)
    · exact_mod_cast Nat.sub_le p r
  linarith

/-- The real sum over the original translated marks; exact transport,
including the excluded offset zero and strict endpoint. -/
noncomputable def translatedWeight (n : ℕ) (A : Finset ℕ) : ℝ :=
  ∑ m ∈ A, 1 / ((n-m : ℕ) : ℝ)

theorem translated_weight_eq {n : ℕ} {A : Finset ℕ}
    (h : TranslatedGreedy n (fun m => m ∈ A)) :
    realCost n (withAnchor n (fun m => m ∈ A)) = translatedWeight n A := by
  classical
  have hm (m : ℕ) (hm : m ∈ A) : 1 ≤ m ∧ m < n := h.inside m hm
  have he : (Finset.range n).filter
      (fun d => 0 < d ∧ withAnchor n (fun m => m ∈ A) d) =
      A.image (fun m => n-m) := by
    ext d
    constructor
    · intro hd
      obtain ⟨hr,hpos,hanc⟩ := Finset.mem_filter.mp hd
      have hdn := Finset.mem_range.mp hr
      obtain ⟨_,hzero|hmem⟩ := hanc
      · omega
      · exact Finset.mem_image.mpr ⟨n-d,hmem,by omega⟩
    · intro hd
      obtain ⟨m,hmA,rfl⟩ := Finset.mem_image.mp hd
      have hbounds := hm m hmA
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by omega,?_⟩
      exact ⟨by omega,Or.inr (by rwa [show n-(n-m)=m by omega])⟩
  unfold realCost translatedWeight
  rw [he,Finset.sum_image]
  intro a ha b hb hab
  have ha' := hm a ha
  have hb' := hm b hb
  change n-a=n-b at hab
  omega

theorem translated_positive_escape (r : ℕ) (hr : 1 < r) (C : ℝ) :
    ∃ D : ℕ, ∀ n > D, ∀ A : Finset ℕ,
      TranslatedGreedy n (fun m => m ∈ A) →
      PositiveAgreement n r D → C < translatedWeight n A := by
  obtain ⟨D,hD⟩ := positive_residue_escape r hr C
  refine ⟨D,?_⟩
  intro n hn A hg hag
  rw [← translated_weight_eq hg]
  exact hD n hn _ (translated_to_greedy hg) hag

theorem translated_negative_escape (r : ℕ) (hr : 0 < r) (C : ℝ) :
    ∃ D : ℕ, ∀ n > D, ∀ A : Finset ℕ,
      TranslatedGreedy n (fun m => m ∈ A) →
      NegativeAgreement n r D → C < translatedWeight n A := by
  obtain ⟨D,hD⟩ := negative_residue_escape r hr C
  refine ⟨D,?_⟩
  intro n hn A hg hag
  rw [← translated_weight_eq hg]
  exact hD n hn _ (translated_to_greedy hg) hag

end Erdos460.IntegerResidue

#print axioms Erdos460.IntegerResidue.prime_tail_supply
#print axioms Erdos460.IntegerResidue.finite_prime_transport
#print axioms Erdos460.IntegerResidue.positive_residue_escape
#print axioms Erdos460.IntegerResidue.negative_residue_escape
#print axioms Erdos460.IntegerResidue.translated_weight_eq
#print axioms Erdos460.IntegerResidue.translated_positive_escape
#print axioms Erdos460.IntegerResidue.translated_negative_escape
