module
public import GreedyShiftOwner

@[expose] public section

/-!
# Exact harmonic defect of an actual masked greedy shift

Charge every disagreement to its least actual non-wheel blocking prime.
The resulting fibers partition the defect exactly. Each prime can appear
only on two residue classes of the original offset, yielding a finite
harmonic tariff even when the active owner sets are endogenous.
-/

open scoped BigOperators
open Finset
namespace Erdos460.GreedyShiftWeight

/-- Translate of the rejected member of a disagreeing pair. -/
def rejectedTranslate (n h a : ℕ) (A : Finset ℕ) : ℕ :=
  if n-a ∈ A then n-(a+h) else n-a

/-- All actual non-wheel prime witnesses at the rejected translate. -/
noncomputable def blockerLabels (b : Bool) (n h a : ℕ) (A : Finset ℕ) :
    Finset ℕ := by
  classical
  let r := rejectedTranslate n h a A
  exact (Icc 2 (a+h)).filter fun p =>
    p.Prime ∧ p ∣ r ∧ ¬ p ∣ h ∧
      ((b=true ∧ p ∣ n) ∨ ∃ w ∈ A, r < w ∧ p ∣ w)

/-- Canonical tariff row; zero is used only for empty witness sets. -/
noncomputable def chargePrime (b : Bool) (n h a : ℕ) (A : Finset ℕ) : ℕ :=
  if H : (blockerLabels b n h a A).Nonempty then
    (blockerLabels b n h a A).min' H else 0

/-- A masked discrepancy has an actual prime label in its finite window. -/
theorem charge_mem {b : Bool} {n h a : ℕ} {A : Finset ℕ}
    (G : Greedy b n A) (ha : 0 < a) (han : a+h<n)
    (hc : Nat.Coprime (n-a) h)
    (hd : (n-a ∈ A ∧ n-(a+h) ∉ A) ∨ (n-(a+h) ∈ A ∧ n-a ∉ A)) :
    chargePrime b n h a A ∈ blockerLabels b n h a A := by
  classical
  let r := rejectedTranslate n h a A
  have hr : r = n-a ∨ r = n-(a+h) := by
    by_cases hm : n-a ∈ A
    · right
      simp [r, rejectedTranslate, hm]
    · left
      simp [r, rejectedTranslate, hm]
  have hrnot : r ∉ A := by
    rcases hd with h₁ | h₂
    · simpa [r, rejectedTranslate, h₁.1] using h₁.2
    · simp [r, rejectedTranslate, h₂.2]
  have hrange : r ∈ Ico 1 n := by
    apply mem_Ico.mpr
    rcases hr with h₁ | h₂ <;> omega
  have he : n-a = n-(a+h)+h := by omega
  obtain ⟨p, hp, hpr, hph, hblock⟩ :=
    GreedyShiftOwner.masked_rejection G he hc hr hrange hrnot
  have hpb : p ≤ a+h := by
    rcases hblock with h₁ | ⟨w, hw, hrw, hpw⟩
    · have hh := Nat.dvd_sub h₁.2 hpr
      have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt (mem_Ico.mp hrange).2) hh
      rcases hr with h₂ | h₂ <;> omega
    · have hh := Nat.dvd_sub hpw hpr
      have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hrw) hh
      have hwd := (mem_Ico.mp (G.1.1 hw)).2
      rcases hr with h₂ | h₂ <;> omega
  have hnon : (blockerLabels b n h a A).Nonempty := by
    refine ⟨p, ?_⟩
    simp only [blockerLabels, mem_filter, mem_Icc]
    exact ⟨⟨hp.two_le,hpb⟩, hp,hpr,hph,hblock⟩
  simpa only [chargePrime, dite_eq_left hnon] using (min'_mem _ hnon)

/-- Exact harmonic accounting over the disjoint charged prime fibers. -/
theorem fiber_weight (D : Finset ℕ) (q : ℕ → ℕ) (w : ℕ → ℝ) :
    ∑ a ∈ D, w a =
      ∑ p ∈ D.image q, ∑ a ∈ D, if q a=p then w a else 0 := by
  classical
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  symm
  rw [sum_eq_single (q a)]
  · simp
  · intro p _ hne
    simp [Ne.symm hne]
  · intro hn
    exact (hn (mem_image_of_mem q ha)).elim

/-- A finite congruence row fits in quotient bins of width p. -/
theorem residue_card_le (D : Finset ℕ) {n L U p : ℕ} (hp : 0<p)
    (hband : ∀ a ∈ D, L≤a ∧ a≤U ∧ a≤n)
    (hres : ∀ a ∈ D, p ∣ n-a) :
    D.card ≤ (U-L)/p+1 := by
  classical
  have h := card_le_card_of_injOn (s := D) (t := range ((U-L)/p+1))
    (fun a => (a-L)/p) (by
      intro a ha
      have ha' := hband a ha
      have hle : a-L ≤ U-L := by omega
      have hdiv : (a-L)/p ≤ (U-L)/p := Nat.div_le_div_right hle
      change (a-L)/p ∈ range ((U-L)/p+1)
      exact mem_range.mpr (Nat.lt_succ_of_le hdiv)) (by
      intro x hx y hy he
      change (x-L)/p = (y-L)/p at he
      have hx' := hband x hx
      have hy' := hband y hy
      have ex := Nat.div_add_mod (x-L) p
      have ey := Nat.div_add_mod (y-L) p
      rw [he] at ex
      have mx := Nat.mod_lt (x-L) hp
      have my := Nat.mod_lt (y-L) hp
      by_contra hne
      rcases lt_or_gt_of_ne hne with hxy | hyx
      · have hd := Nat.dvd_sub (hres x hx) (hres y hy)
        rw [show n-x-(n-y)=y-x by omega] at hd
        have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hxy) hd
        omega
      · have hd := Nat.dvd_sub (hres y hy) (hres x hx)
        rw [show n-y-(n-x)=x-y by omega] at hd
        have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hyx) hd
        omega)
  simpa only [card_range] using h

/-- Harmonic mass of one residue row is at most its quotient-bin count
divided by the lower shell edge. -/
theorem residue_mass_le (D : Finset ℕ) {n L U p : ℕ} (hp : 0<p)
    (hL : 0<L) (hband : ∀ a ∈ D, L≤a ∧ a≤U ∧ a≤n) :
    ∑ a ∈ D, (if p ∣ n-a then (1:ℝ)/a else 0) ≤
      (((U-L)/p+1 : ℕ) : ℝ)/L := by
  classical
  let E := D.filter (fun a => p ∣ n-a)
  have hcard : E.card ≤ (U-L)/p+1 :=
    residue_card_le E hp (fun a ha => hband a (mem_filter.mp ha).1)
      (fun a ha => (mem_filter.mp ha).2)
  have he : (∑ a ∈ D, if p ∣ n-a then (1:ℝ)/a else 0) =
      ∑ a ∈ E, (1:ℝ)/a := by
    simp only [E, sum_filter]
  rw [he]
  calc
    ∑ a ∈ E, (1:ℝ)/a ≤ ∑ a ∈ E, (1:ℝ)/L := by
      apply sum_le_sum
      intro a ha
      have hla : L≤a := (hband a (mem_filter.mp ha).1).1
      exact one_div_le_one_div_of_le (by exact_mod_cast hL) (by exact_mod_cast hla)
    _ = (E.card:ℝ)/L := by simp [div_eq_mul_inv, nsmul_eq_mul]
    _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

/-- Every canonical charged prime is prime and outside the wheel. -/
theorem charged_prime_is_unshared {b : Bool} {n h a : ℕ} {A : Finset ℕ}
    (G : Greedy b n A) (ha : 0 < a) (han : a+h<n)
    (hc : Nat.Coprime (n-a) h)
    (hd : (n-a ∈ A ∧ n-(a+h) ∉ A) ∨ (n-(a+h) ∈ A ∧ n-a ∉ A)) :
    (chargePrime b n h a A).Prime ∧ ¬ chargePrime b n h a A ∣ h := by
  have hp := charge_mem G ha han hc hd
  simp only [blockerLabels, mem_filter, mem_Icc] at hp
  exact ⟨hp.2.1,hp.2.2.2.1⟩

/-- An actual charged prime fits into at most two residue rows of the
original offset, irrespective of its endogenous owner. -/
theorem actual_row_le {b : Bool} {n h L U p : ℕ} {A D : Finset ℕ}
    (G : Greedy b n A) (hL : 0<L)
    (hband : ∀ a ∈ D, L≤a ∧ a≤U ∧ a+h<n)
    (hc : ∀ a ∈ D, Nat.Coprime (n-a) h)
    (hd : ∀ a ∈ D, (n-a ∈ A ∧ n-(a+h) ∉ A) ∨
      (n-(a+h) ∈ A ∧ n-a ∉ A))
    (hp : 0<p) :
    ∑ a ∈ D, (if chargePrime b n h a A=p then (1:ℝ)/a else 0) ≤
      2*(((U-L)/p+1 : ℕ) : ℝ)/L := by
  classical
  have hbound : (∑ a ∈ D, if chargePrime b n h a A=p then (1:ℝ)/a else 0) ≤
      ∑ a ∈ D, ((if p ∣ n-a then (1:ℝ)/a else 0) +
        (if p ∣ n-h-a then (1:ℝ)/a else 0)) := by
    apply sum_le_sum
    intro a ha
    have hb := hband a ha
    by_cases he : chargePrime b n h a A=p
    · have hmem := charge_mem G (show 0<a by omega) hb.2.2 (hc a ha) (hd a ha)
      rw [he] at hmem
      simp only [blockerLabels, mem_filter, mem_Icc] at hmem
      have hh := hmem.2.2.1
      by_cases hm : n-a ∈ A
      · have ht : p ∣ n-h-a := by
          simpa [rejectedTranslate, hm, show n-(a+h)=n-h-a by omega] using hh
        rw [ite_eq_left he, ite_eq_left ht]
        have hn : 0 ≤ (if p ∣ n-a then (1:ℝ)/a else 0) := by
          split_ifs <;> positivity
        linarith
      · have ht : p ∣ n-a := by
          simpa [rejectedTranslate, hm] using hh
        rw [ite_eq_left he, ite_eq_left ht]
        have hn : 0 ≤ (if p ∣ n-h-a then (1:ℝ)/a else 0) := by
          split_ifs <;> positivity
        linarith
    · simp only [he, ite_false]
      split_ifs <;> positivity
  have h0 := residue_mass_le D (n := n) (p := p) hp hL
    (fun a ha => ⟨(hband a ha).1,(hband a ha).2.1,by have := (hband a ha).2.2; omega⟩)
  have h1 := residue_mass_le D (n := n-h) (p := p) hp hL
    (fun a ha => ⟨(hband a ha).1,(hband a ha).2.1,by have := (hband a ha).2.2; omega⟩)
  rw [sum_add_distrib] at hbound
  calc
    _ ≤ _ := hbound
    _ ≤ _ := add_le_add h0 h1
    _ = _ := by ring

/-- Exact defect weight is bounded by the active non-wheel prime tariff:
the image of the canonical labels, not the collection of all primes. -/
theorem actual_defect_tariff {b : Bool} {n h L U : ℕ} {A D : Finset ℕ}
    (G : Greedy b n A) (hL : 0<L)
    (hband : ∀ a ∈ D, L≤a ∧ a≤U ∧ a+h<n)
    (hc : ∀ a ∈ D, Nat.Coprime (n-a) h)
    (hd : ∀ a ∈ D, (n-a ∈ A ∧ n-(a+h) ∉ A) ∨
      (n-(a+h) ∈ A ∧ n-a ∉ A)) :
    ∑ a ∈ D, (1:ℝ)/a ≤
      ∑ p ∈ D.image (fun a => chargePrime b n h a A),
        2*(((U-L)/p+1 : ℕ) : ℝ)/L := by
  classical
  rw [fiber_weight D (fun a => chargePrime b n h a A) (fun a => (1:ℝ)/a)]
  apply sum_le_sum
  intro p hp
  obtain ⟨a,ha,he⟩ := mem_image.mp hp
  have hb := hband a ha
  have hp' := (charged_prime_is_unshared G (show 0<a by omega) hb.2.2
    (hc a ha) (hd a ha)).1.pos
  exact actual_row_le G hL hband hc hd (he ▸ hp')

end Erdos460.GreedyShiftWeight

#print axioms Erdos460.GreedyShiftWeight.charge_mem
#print axioms Erdos460.GreedyShiftWeight.fiber_weight
#print axioms Erdos460.GreedyShiftWeight.residue_card_le
#print axioms Erdos460.GreedyShiftWeight.residue_mass_le
#print axioms Erdos460.GreedyShiftWeight.charged_prime_is_unshared
#print axioms Erdos460.GreedyShiftWeight.actual_row_le
#print axioms Erdos460.GreedyShiftWeight.actual_defect_tariff
