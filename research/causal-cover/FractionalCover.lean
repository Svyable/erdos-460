import AcquisitionFixedPoint

/-!
Formalizes the written prefix-packing exactness argument in
research/ExactSignedPrimeDual.md, section 1 (2026-12-07).
This is existing written mathematics moved into Lean, not a new
mechanism or an analytic resolution of Erdos 460.

Weights are nonnegative integers with an arbitrary common scale.
For positive scale, clearing common denominators covers rational
fractional vectors. The formal statements themselves are over Nat.
Zero is the anchor; the prefix is [0,D) with D <= n. There is no
coordinate cap. The unit mark n-a=1 may carry excess mass.
-/
set_option warningAsError true

namespace Erdos460.FractionalCover
open Acquisition

def sumBelow (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => sumBelow f k + f k

theorem sumBelow_zero (f : Nat → Nat) (D : Nat)
    (hz : ∀ a, a < D → f a = 0) : sumBelow f D = 0 := by
  induction D with
  | zero => rfl
  | succ D ih =>
    simp only [sumBelow, ih (fun a ha => hz a (by omega)), hz D (by omega)]

theorem sumBelow_mono (f g : Nat → Nat) (D : Nat)
    (h : ∀ a, a < D → f a ≤ g a) : sumBelow f D ≤ sumBelow g D := by
  induction D with
  | zero => exact Nat.le_refl 0
  | succ D ih =>
    exact Nat.add_le_add (ih (fun a ha => h a (by omega))) (h D (by omega))

theorem term_le_sumBelow (f : Nat → Nat) {a D : Nat} (ha : a < D) :
    f a ≤ sumBelow f D := by
  induction D with
  | zero => omega
  | succ D ih =>
    by_cases he : a = D
    · subst a
      simp only [sumBelow]
      omega
    · have hlt : a < D := by omega
      have := ih hlt
      simp only [sumBelow]
      omega

theorem pair_le_sumBelow (f : Nat → Nat) {a b D : Nat}
    (ha : a < D) (hb : b < D) (hne : a ≠ b) :
    f a + f b ≤ sumBelow f D := by
  induction D with
  | zero => omega
  | succ D ih =>
    by_cases hA : a = D
    · subst a
      have hlt : b < D := by omega
      have := term_le_sumBelow f hlt
      simp only [sumBelow]
      omega
    · by_cases hB : b = D
      · subst b
        have hlt : a < D := by omega
        have := term_le_sumBelow f hlt
        simp only [sumBelow]
        omega
      · have hltA : a < D := by omega
        have hltB : b < D := by omega
        have := ih hltA hltB
        simp only [sumBelow]
        omega

theorem sumBelow_at_most_one (f : Nat → Nat) (D scale : Nat)
    (hle : ∀ a, a < D → f a ≤ scale)
    (huniq : ∀ a b, a < D → b < D → f a ≠ 0 → f b ≠ 0 → a = b) :
    sumBelow f D ≤ scale := by
  induction D with
  | zero => exact Nat.zero_le _
  | succ D ih =>
    by_cases hz : f D = 0
    · simp only [sumBelow, hz, Nat.add_zero]
      exact ih (fun a ha => hle a (by omega))
        (fun a b ha hb => huniq a b (by omega) (by omega))
    · have hzall : ∀ a, a < D → f a = 0 := by
        intro a ha
        by_cases hzero : f a = 0
        · exact hzero
        · have := huniq a D (by omega) (by omega) hzero hz
          omega
      rw [sumBelow, sumBelow_zero f D hzall, Nat.zero_add]
      exact hle D (by omega)

def blockerMass (n : Nat) (x : Nat → Nat) (a : Nat) : Nat :=
  sumBelow (fun b => if Nat.Coprime (n-a) (n-b) then 0 else x b) a

def primeMass (n D : Nat) (x : Nat → Nat) (p : Nat) : Nat :=
  sumBelow (fun a => if p ∣ n-a then x a else 0) D

structure Feasible (n D scale : Nat) (x : Nat → Nat) : Prop where
  prefix_le : D ≤ n
  coverage : ∀ a, a < D → scale ≤ x a + blockerMass n x a
  packing : ∀ p, Prime p → primeMass n D x p ≤ scale

theorem rejected_has_blocker {n a : Nat} {S : Nat → Prop}
    (g : Greedy n S) (ha : a < n) (hns : ¬ S a) :
    ∃ b, b < a ∧ S b ∧ ¬ Nat.Coprime (n-a) (n-b) := by
  classical
  apply Classical.byContradiction
  intro hn
  apply hns
  apply (g a).mpr
  refine ⟨ha, ?_⟩
  intro b hb hs
  by_cases hc : Nat.Coprime (n-a) (n-b)
  · exact hc
  · exact False.elim (hn ⟨b,hb,hs,hc⟩)

theorem conflict_pair_budget {n D scale a b : Nat} {x : Nat → Nat}
    (h : Feasible n D scale x) (ha : a < D) (hb : b < D)
    (hne : a ≠ b) (hc : ¬ Nat.Coprime (n-a) (n-b)) :
    x a + x b ≤ scale := by
  have hm : 0 < n-a := by have := h.prefix_le; omega
  have hgp := Nat.gcd_pos_of_pos_left (n-b) hm
  change Nat.gcd (n-a) (n-b) ≠ 1 at hc
  obtain ⟨p,hp,hpg⟩ := prime_factor (by omega : 1 < Nat.gcd (n-a) (n-b))
  have hpa := Nat.dvd_trans hpg (Nat.gcd_dvd_left (n-a) (n-b))
  have hpb := Nat.dvd_trans hpg (Nat.gcd_dvd_right (n-a) (n-b))
  have hpair := pair_le_sumBelow (fun c => if p ∣ n-c then x c else 0) ha hb hne
  have hpack := h.packing p hp
  simp only [ite_eq_left hpa, ite_eq_left hpb] at hpair
  exact Nat.le_trans hpair hpack

theorem nonunit_budget {n D scale a : Nat} {x : Nat → Nat}
    (h : Feasible n D scale x) (ha : a < D) (hm : 1 < n-a) :
    x a ≤ scale := by
  obtain ⟨p,hp,hpa⟩ := prime_factor hm
  have ht := term_le_sumBelow (fun c => if p ∣ n-c then x c else 0) ha
  simp only [ite_eq_left hpa] at ht
  exact Nat.le_trans ht (h.packing p hp)

/-- Induction over the actual chronological greedy scan. -/
theorem chronological_rigidity {n D scale : Nat} {x : Nat → Nat}
    {S : Nat → Prop} (g : Greedy n S) (h : Feasible n D scale x) :
    ∀ a, a < D → (S a → scale ≤ x a) ∧ (¬ S a → x a = 0) := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro ha
    constructor
    · intro hs
      have hz : blockerMass n x a = 0 := by
        apply sumBelow_zero
        intro b hb
        by_cases hc : Nat.Coprime (n-a) (n-b)
        · simp only [ite_eq_left hc]
        · have hns : ¬ S b := fun hsb => hc (((g a).mp hs).2 b hb hsb)
          have heq := (ih b hb (by omega)).2 hns
          simp only [ite_eq_right hc, heq]
      have := h.coverage a ha
      rw [hz, Nat.add_zero] at this
      exact this
    · intro hns
      have han : a < n := by have := h.prefix_le; omega
      obtain ⟨b,hba,hbs,hbc⟩ := rejected_has_blocker g han hns
      have hlower := (ih b hba (by omega)).1 hbs
      have hpair := conflict_pair_budget h ha (by omega) (by omega) hbc
      omega

noncomputable def greedyWeight (scale : Nat) (S : Nat → Prop) (a : Nat) : Nat :=
  open Classical in
  if S a then scale else 0

theorem selected_nonunit_exact {n D scale a : Nat} {x : Nat → Nat}
    {S : Nat → Prop} (g : Greedy n S) (h : Feasible n D scale x)
    (ha : a < D) (hs : S a) (hm : 1 < n-a) : x a = scale := by
  have hlo := (chronological_rigidity g h a ha).1 hs
  have hhi := nonunit_budget h ha hm
  omega

theorem nonunit_exact {n D scale a : Nat} {x : Nat → Nat}
    {S : Nat → Prop} (g : Greedy n S) (h : Feasible n D scale x)
    (ha : a < D) (hm : n-a ≠ 1) : x a = greedyWeight scale S a := by
  classical
  by_cases hs : S a
  · have hpos : 0 < n-a := by have := h.prefix_le; omega
    simp only [greedyWeight, ite_eq_left hs]
    exact selected_nonunit_exact g h ha hs (by omega)
  · simp only [greedyWeight, ite_eq_right hs]
    exact (chronological_rigidity g h a ha).2 hs

theorem unit_lower {n D scale a : Nat} {x : Nat → Nat}
    (h : Feasible n D scale x) (ha : a < D) (hm : n-a = 1) :
    scale ≤ x a := by
  have hz : blockerMass n x a = 0 := by
    apply sumBelow_zero
    intro b _
    simp only [hm, Nat.Coprime, Nat.gcd_one_left, ite_true]
  have hh := h.coverage a ha
  rw [hz, Nat.add_zero] at hh
  exact hh

theorem greedyWeight_le {n D scale : Nat} {x : Nat → Nat}
    {S : Nat → Prop} (g : Greedy n S) (h : Feasible n D scale x)
    (a : Nat) (ha : a < D) : greedyWeight scale S a ≤ x a := by
  classical
  by_cases hs : S a
  · simp only [greedyWeight, ite_eq_left hs]
    exact (chronological_rigidity g h a ha).1 hs
  · simp only [greedyWeight, ite_eq_right hs]
    exact Nat.zero_le _

theorem every_cost_lower_bound {n D scale : Nat} {x : Nat → Nat}
    {S : Nat → Prop} (g : Greedy n S) (h : Feasible n D scale x)
    (cost : Nat → Nat) :
    sumBelow (fun a => cost a * greedyWeight scale S a) D ≤
      sumBelow (fun a => cost a * x a) D := by
  apply sumBelow_mono
  intro a ha
  exact Nat.mul_le_mul_left (cost a) (greedyWeight_le g h a ha)

/-- Converse: the scaled actual scan satisfies every packing and coverage row. -/
theorem canonical_feasible {n D scale : Nat} {S : Nat → Prop}
    (g : Greedy n S) (hD : D ≤ n) :
    Feasible n D scale (greedyWeight scale S) := by
  classical
  refine ⟨hD, ?_, ?_⟩
  · intro a ha
    by_cases hs : S a
    · simp only [greedyWeight, ite_eq_left hs]
      exact Nat.le_add_right _ _
    · obtain ⟨b,hba,hbs,hbc⟩ :=
        rejected_has_blocker g (by omega : a < n) hs
      have ht := term_le_sumBelow
        (fun c => if Nat.Coprime (n-a) (n-c) then 0 else greedyWeight scale S c) hba
      simp only [ite_eq_right hbc, greedyWeight, ite_eq_left hbs] at ht
      exact Nat.le_trans ht (Nat.le_add_left _ _)
  · intro p hp
    apply sumBelow_at_most_one
    · intro a _
      by_cases hpa : p ∣ n-a
      · by_cases hs : S a
        · simpa only [ite_eq_left hpa, greedyWeight, ite_eq_left hs] using (Nat.le_refl scale)
        · simpa only [ite_eq_left hpa, greedyWeight, ite_eq_right hs] using (Nat.zero_le scale)
      · simpa only [ite_eq_right hpa] using (Nat.zero_le scale)
    · intro a b _ _ hA hB
      have hpa : p ∣ n-a := by
        by_cases hpa : p ∣ n-a
        · exact hpa
        · simp only [ite_eq_right hpa] at hA
          exact False.elim (hA rfl)
      have hpb : p ∣ n-b := by
        by_cases hpb : p ∣ n-b
        · exact hpb
        · simp only [ite_eq_right hpb] at hB
          exact False.elim (hB rfl)
      have hsa : S a := by
        by_cases hs : S a
        · exact hs
        · simp only [ite_eq_left hpa, greedyWeight, ite_eq_right hs] at hA
          exact False.elim (hA rfl)
      have hsb : S b := by
        by_cases hs : S b
        · exact hs
        · simp only [ite_eq_left hpb, greedyWeight, ite_eq_right hs] at hB
          exact False.elim (hB rfl)
      exact unique_owner g hp hsa hsb hpa hpb

/-- Full classification, including the only slack coordinate. -/
theorem feasible_iff_unit_slack {n D scale : Nat} {x : Nat → Nat}
    {S : Nat → Prop} (g : Greedy n S) (hD : D ≤ n) :
    Feasible n D scale x ↔
      ∀ a, a < D →
        (n-a = 1 → scale ≤ x a) ∧
        (n-a ≠ 1 → x a = greedyWeight scale S a) := by
  classical
  constructor
  · intro h a ha
    exact ⟨unit_lower h ha, nonunit_exact g h ha⟩
  · intro hx
    have point : ∀ a, a < D → greedyWeight scale S a ≤ x a := by
      intro a ha
      by_cases hm : n-a = 1
      · have hs := (hx a ha).1 hm
        by_cases hsa : S a
        · simpa only [greedyWeight, ite_eq_left hsa] using hs
        · simp only [greedyWeight, ite_eq_right hsa]
          exact Nat.zero_le _
      · rw [(hx a ha).2 hm]
        exact Nat.le_refl _
    have hcan := canonical_feasible (scale := scale) g hD
    refine ⟨hD, ?_, ?_⟩
    · intro a ha
      have hmono : blockerMass n (greedyWeight scale S) a ≤ blockerMass n x a := by
        apply sumBelow_mono
        intro b hb
        by_cases hc : Nat.Coprime (n-a) (n-b)
        · simpa only [ite_eq_left hc] using (Nat.le_refl 0)
        · simpa only [ite_eq_right hc] using point b (by omega)
      exact Nat.le_trans (hcan.coverage a ha) (Nat.add_le_add (point a ha) hmono)
    · intro p hp
      have hmono : primeMass n D x p ≤ primeMass n D (greedyWeight scale S) p := by
        apply sumBelow_mono
        intro a ha
        by_cases hpa : p ∣ n-a
        · have hm : n-a ≠ 1 := by
            intro he
            rw [he] at hpa
            have heq : p = 1 := Nat.dvd_one.mp hpa
            have := hp.1
            omega
          simpa only [ite_eq_left hpa, (hx a ha).2 hm] using
            (Nat.le_refl (greedyWeight scale S a))
        · simpa only [ite_eq_right hpa] using (Nat.le_refl 0)
      exact Nat.le_trans hmono (hcan.packing p hp)

theorem capped_unique {n D scale : Nat} {x : Nat → Nat}
    {S : Nat → Prop} (g : Greedy n S) (h : Feasible n D scale x)
    (hcap : ∀ a, a < D → x a ≤ scale) :
    ∀ a, a < D → x a = greedyWeight scale S a := by
  classical
  intro a ha
  by_cases hs : S a
  · simp only [greedyWeight, ite_eq_left hs]
    have hlo := (chronological_rigidity g h a ha).1 hs
    have hhi := hcap a ha
    omega
  · simp only [greedyWeight, ite_eq_right hs]
    exact (chronological_rigidity g h a ha).2 hs

theorem proper_prefix_unique {n D scale : Nat} {x : Nat → Nat}
    {S : Nat → Prop} (g : Greedy n S) (h : Feasible n D scale x)
    (hD : D < n) :
    ∀ a, a < D → x a = greedyWeight scale S a := by
  intro a ha
  exact nonunit_exact g h ha (by omega)

/-- With coverage alone a rejected coordinate can remain positive. -/
theorem packing_falsifier :
    (∀ a, a < 4 → 1 ≤ (1 : Nat) + blockerMass 4 (fun _ => 1) a) ∧
    primeMass 4 4 (fun _ => 1) 2 = 2 := by
  constructor
  · intro a _
    exact Nat.le_add_right _ _
  · decide

/-- The unit really has slack even when scale=0; it must not be silently capped. -/
theorem zero_scale_unit_slack :
    Feasible 2 2 0 (fun a => if a = 1 then 7 else 0) := by
  apply (feasible_iff_unit_slack (selected_greedy 2) (by decide)).mpr
  intro a ha
  have hh : a = 0 ∨ a = 1 := by omega
  rcases hh with hh | hh
  · subst a
    constructor
    · intro hfalse
      omega
    · intro _
      simp [greedyWeight]
  · subst a
    constructor
    · intro _
      decide
    · intro hfalse
      exact False.elim (hfalse rfl)

#print axioms conflict_pair_budget
#print axioms nonunit_budget
#print axioms chronological_rigidity
#print axioms selected_nonunit_exact
#print axioms nonunit_exact
#print axioms unit_lower
#print axioms greedyWeight_le
#print axioms every_cost_lower_bound
#print axioms canonical_feasible
#print axioms feasible_iff_unit_slack
#print axioms capped_unique
#print axioms proper_prefix_unique
#print axioms packing_falsifier
#print axioms zero_scale_unit_slack

end Erdos460.FractionalCover
