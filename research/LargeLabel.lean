import research.ExceptionPincer

/-! Payment for a large prime relative to its owner, charging all return
steps at once. This explicitly controls reuse across shells. -/
open Finset
namespace Erdos460.LargeLabel

noncomputable def H (D : ℕ) : ℝ := ∑ j ∈ Icc 1 D, 1/(j:ℝ)

/-- For one owner and one prime label, all return weights are controlled
by one harmonic budget; no prime distribution or disjoint shells used. -/
theorem all_returns_mass (P : Finset ℕ) (s b q D : ℕ) (hq : 0 < q)
    (rows : ∀ p ∈ P, b < s+p ∧ s+p ≤ D ∧ q ∣ s+p-b) :
    SixReturns.mass s P ≤ (1/(q:ℝ))*H D := by
  classical
  let f := fun p : ℕ => (s+p-b)/q
  have eq : ∀ p ∈ P, q*f p = s+p-b := fun p hp =>
    Nat.mul_div_cancel' (rows p hp).2.2
  have inject : Set.InjOn f (P : Set ℕ) := by
    intro p hp r hr e
    have a := eq p hp
    rw [e,eq r hr] at a
    have h1 := (rows p hp).1
    have h2 := (rows r hr).1
    omega
  have into : ∀ p ∈ P, f p ∈ Icc 1 D := by
    intro p hp
    obtain ⟨lo,hi,d⟩ := rows p hp
    have j : 0<f p := by
      by_contra! no
      have e := eq p hp
      rw [show f p=0 by omega,mul_zero] at e
      omega
    refine mem_Icc.mpr ⟨j,?_⟩
    exact (Nat.div_le_self (s+p-b) q).trans (by omega)
  unfold SixReturns.mass H
  rw [mul_sum]
  apply sum_le_sum_of_injOn f inject (image_subset_iff.mpr into)
  · intro p hp
    have e : (q:ℝ)*(f p:ℝ) = ((s+p-b : ℕ):ℝ) := by exact_mod_cast eq p hp
    have le : s+p-b ≤ s+p := by omega
    have j := (mem_Icc.mp (into p hp)).1
    rw [one_div_mul_one_div]
    apply one_div_le_one_div_of_le (by positivity)
    rw [e]
    exact_mod_cast le
  · intros; positivity

/-- Large labels on a single owner spend actual integer height. -/
theorem owner_large_mass (Q : Finset ℕ) (P : ℕ → Finset ℕ)
    (m s b D K L : ℕ) (hm : 0 < m) (hL : 0 < L) (height : m ≤ 2^K)
    (labels : ∀ q ∈ Q, q.Prime ∧ q∣m ∧ L*(b+1)≤q)
    (rows : ∀ q ∈ Q, ∀ p ∈ P q, b < s+p ∧ s+p ≤ D ∧ q∣s+p-b) :
    (∑ q ∈ Q, SixReturns.mass s (P q)) ≤
      (K:ℝ)*H D/((L:ℝ)*((b:ℝ)+1)) := by
  have card := ExceptionPincer.height_card hm (by decide : 1<2) Q
    (fun q h => ⟨(labels q h).1,(labels q h).1.two_le,(labels q h).2.1⟩) height
  have Hnn : 0 ≤ H D := by unfold H; positivity
  have Lpos : 0 < (L:ℝ)*((b:ℝ)+1) := by positivity
  calc
    _ ≤ ∑ q ∈ Q, (1/(q:ℝ))*H D := by
      apply sum_le_sum
      intro q h
      exact all_returns_mass (P q) s b q D (labels q h).1.pos (rows q h)
    _ ≤ ∑ _q ∈ Q, (1/((L:ℝ)*((b:ℝ)+1)))*H D := by
      apply sum_le_sum
      intro q h
      have r : (L:ℝ)*((b:ℝ)+1) ≤ q := by exact_mod_cast (labels q h).2.2
      exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le Lpos r) Hnn
    _ = (Q.card:ℝ)*H D/((L:ℝ)*((b:ℝ)+1)) := by
      rw [sum_const,nsmul_eq_mul]
      ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast card) Hnn) Lpos.le

private theorem mass_union_le (s : ℕ) (A B : Finset ℕ) :
    SixReturns.mass s (A ∪ B) ≤ SixReturns.mass s A + SixReturns.mass s B := by
  have hn : 0 ≤ SixReturns.mass s (A ∩ B) := by unfold SixReturns.mass; positivity
  have e : SixReturns.mass s (A ∪ B) + SixReturns.mass s (A ∩ B) =
      SixReturns.mass s A + SixReturns.mass s B := by
    unfold SixReturns.mass
    exact sum_union_inter
  linarith

private theorem mass_biUnion_le (s : ℕ) (Q : Finset ℕ) (F : ℕ → Finset ℕ) :
    SixReturns.mass s (Q.biUnion F) ≤ ∑ q ∈ Q, SixReturns.mass s (F q) := by
  classical
  induction Q using Finset.induction_on with
  | empty => simp [SixReturns.mass]
  | @insert q Q nq ih =>
    rw [biUnion_insert,sum_insert nq]
    exact (mass_union_le s _ _).trans (add_le_add le_rfl ih)

def labels (n T L m : ℕ) : Finset ℕ :=
  (Icc 2 T).filter fun q => q.Prime ∧ q ∣ m ∧ L*(n-m+1) ≤ q

noncomputable def blockFiber (n s D : ℕ) (A : Finset ℕ) (m q : ℕ) : Finset ℕ :=
  open Classical in (SixReturns.distant n s D A).filter fun p =>
    n-(s+p) < m ∧ q ∣ n-(s+p)

/-- Actual probes with some large-relative blocker, union over owners
and labels. Both unions are upper-bounded by nonnegative sums. -/
noncomputable def largeProbes (n s D L : ℕ) (A : Finset ℕ) : Finset ℕ :=
  open Classical in (insert n A).biUnion fun m =>
    (labels n (s+D) L m).biUnion (blockFiber n s D A m)

/-- The cross-shell large-relative label bound is pointwise at actual
integer height. The anchor pays one, all other owners pay selected weight.
Overlaps among owners or prime labels are harmless, not counted as
disjoint. -/
theorem large_probe_mass {n s D K L : ℕ} {A : Finset ℕ}
    (G : Greedy true n A) (hi : s+D < n) (hL : 0 < L) (height : n ≤ 2^K) :
    SixReturns.mass s (largeProbes n s D L A) ≤
      ((K:ℝ)*H (s+D)/(L:ℝ))*(1+weight n A) := by
  classical
  let O := insert n A
  let Q := fun m => labels n (s+D) L m
  let P := fun m q => blockFiber n s D A m q
  have ran : ∀ m ∈ O, 0 < m ∧ m ≤ n := by
    intro m h
    rcases mem_insert.mp h with e | ma
    · subst m
      omega
    · have t := mem_Ico.mp (G.1.1 ma)
      omega
  have own : ∀ m ∈ O, (∑ q ∈ Q m, SixReturns.mass s (P m q)) ≤
      (K:ℝ)*H (s+D)/((L:ℝ)*(((n-m:ℕ):ℝ)+1)) := by
    intro m hm
    refine owner_large_mass (Q m) (P m) m s (n-m) (s+D) K L
      (ran m hm).1 hL ((ran m hm).2.trans height) ?_ ?_
    · intro q h
      exact (mem_filter.mp h).2
    · intro q h p hp
      obtain ⟨pr,ear,div⟩ := mem_filter.mp hp
      obtain ⟨source,_,_⟩ := mem_filter.mp pr
      have pd := (mem_Icc.mp (mem_filter.mp source).1).2
      have md := (mem_filter.mp h).2.2.1
      have mn := (ran m hm).2
      refine ⟨by omega,by omega,?_⟩
      have gap := Nat.dvd_sub md div
      rwa [show m-(n-(s+p))=s+p-(n-m) by omega] at gap
  have bound : SixReturns.mass s (largeProbes n s D L A) ≤
      ∑ m ∈ O, ∑ q ∈ Q m, SixReturns.mass s (P m q) := by
    unfold largeProbes
    apply (mass_biUnion_le s O (fun m => (Q m).biUnion (P m))).trans
    exact sum_le_sum (fun m _ => mass_biUnion_le s (Q m) (P m))
  have Hnn : 0 ≤ H (s+D) := by unfold H; positivity
  have anc : n ∉ A := fun h => (mem_Ico.mp (G.1.1 h)).2.ne rfl
  have osum : (∑ m ∈ O, 1/(((n-m:ℕ):ℝ)+1)) ≤ 1+weight n A := by
    unfold O
    rw [sum_insert anc]
    norm_num
    unfold weight
    apply sum_le_sum
    intro m hm
    have r := (mem_Ico.mp (G.1.1 hm)).2
    have pos : 0 < ((n-m:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt r
    simpa only [one_div] using (one_div_le_one_div_of_le pos (by linarith : ((n-m:ℕ):ℝ) ≤ ((n-m:ℕ):ℝ)+1))
  calc
    _ ≤ ∑ m ∈ O, (K:ℝ)*H (s+D)/((L:ℝ)*(((n-m:ℕ):ℝ)+1)) :=
      bound.trans (sum_le_sum own)
    _ = ((K:ℝ)*H (s+D)/(L:ℝ))*(∑ m ∈ O, 1/(((n-m:ℕ):ℝ)+1)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro m _
      rw [div_mul_eq_div_div]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left osum (by positivity)

end Erdos460.LargeLabel
#print axioms Erdos460.LargeLabel.all_returns_mass
#print axioms Erdos460.LargeLabel.owner_large_mass

#print axioms Erdos460.LargeLabel.large_probe_mass
