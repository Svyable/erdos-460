import Mathlib

open scoped BigOperators

namespace Erdos1210.SemiprimeRounding

/-- A finite nonnegative fractional packing with capacity one in each owner
fibre is dominated by a choice of at most one representative per owner.
No optimizer-existence or matching-polytope theorem is used. -/
theorem owner_class_rounding {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (owner : α → β) (w x : α → ℝ)
    (hw : ∀ e ∈ S, 0 ≤ w e)
    (hx : ∀ e ∈ S, 0 ≤ x e)
    (hcap : ∀ p ∈ S.image owner,
      (∑ e ∈ S.filter (fun e => owner e = p), x e) ≤ 1) :
    ∃ T : Finset α, T ⊆ S ∧ Set.InjOn owner (T : Set α) ∧
      (∑ e ∈ S, w e * x e) ≤ ∑ e ∈ T, w e := by
  classical
  by_cases hS : S = ∅
  · refine ⟨∅, by simp, ?_, by simp [hS]⟩
    intro a ha b hb hab
    simp at ha
  obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr hS
  let P : Finset β := S.image owner
  have hchoice : ∀ p : β, ∃ e : α, e ∈ S ∧
      (p ∈ P → owner e = p ∧
        ∀ a ∈ S, owner a = p → w a ≤ w e) := by
    intro p
    by_cases hp : p ∈ P
    · have hne : (S.filter (fun e => owner e = p)).Nonempty := by
        rcases Finset.mem_image.mp hp with ⟨a, ha, hoa⟩
        exact ⟨a, Finset.mem_filter.mpr ⟨ha, hoa⟩⟩
      obtain ⟨e, he, hmax⟩ :=
        Finset.exists_max_image (S.filter (fun e => owner e = p)) w hne
      refine ⟨e, (Finset.mem_filter.mp he).1, ?_⟩
      intro _
      refine ⟨(Finset.mem_filter.mp he).2, ?_⟩
      intro a ha hoa
      exact hmax a (Finset.mem_filter.mpr ⟨ha, hoa⟩)
    · exact ⟨e₀, he₀, fun hp' => (hp hp').elim⟩
  choose f hfmem hf using hchoice
  have hown : ∀ p ∈ P, owner (f p) = p := fun p hp => (hf p hp).1
  have hfi : Set.InjOn f (P : Set β) := by
    intro p hp q hq heq
    calc
      p = owner (f p) := (hown p hp).symm
      _ = owner (f q) := congrArg owner heq
      _ = q := hown q hq
  refine ⟨P.image f, ?_, ?_, ?_⟩
  · intro e he
    rcases Finset.mem_image.mp he with ⟨p, hp, rfl⟩
    exact hfmem p
  · intro a ha b hb hab
    rcases Finset.mem_image.mp ha with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨q, hq, rfl⟩
    have hpq : p = q :=
      (hown p hp).symm.trans (hab.trans (hown q hq))
    exact congrArg f hpq
  · calc
      (∑ e ∈ S, w e * x e) =
          ∑ p ∈ P, ∑ e ∈ S.filter (fun e => owner e = p), w e * x e := by
        symm
        exact Finset.sum_fiberwise_of_maps_to
          (fun e he => Finset.mem_image_of_mem owner he) (fun e => w e * x e)
      _ ≤ ∑ p ∈ P, w (f p) := by
        apply Finset.sum_le_sum
        intro p hp
        calc
          (∑ e ∈ S.filter (fun e => owner e = p), w e * x e) ≤
              ∑ e ∈ S.filter (fun e => owner e = p), w (f p) * x e := by
            apply Finset.sum_le_sum
            intro e he
            obtain ⟨heS, heo⟩ := Finset.mem_filter.mp he
            exact mul_le_mul_of_nonneg_right ((hf p hp).2 e heS heo) (hx e heS)
          _ = w (f p) * (∑ e ∈ S.filter (fun e => owner e = p), x e) := by
            rw [Finset.mul_sum]
          _ ≤ w (f p) * 1 :=
            mul_le_mul_of_nonneg_left (hcap p hp) (hw (f p) (hfmem p))
          _ = w (f p) := mul_one _
      _ = ∑ e ∈ P.image f, w e := (Finset.sum_image hfi).symm

/-- Charge each fractional item once to its owner. The tariff may depend
on the owner, and the item weight itself need not be nonnegative. -/
theorem owner_tail_budget {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (P : Finset β) (owner : α → β)
    (w x : α → ℝ) (tariff : β → ℝ)
    (hmap : ∀ e ∈ S, owner e ∈ P)
    (hx : ∀ e ∈ S, 0 ≤ x e)
    (hcap : ∀ p ∈ P,
      (∑ e ∈ S.filter (fun e => owner e = p), x e) ≤ 1)
    (htariff : ∀ p ∈ P, 0 ≤ tariff p)
    (hw : ∀ e ∈ S, w e ≤ tariff (owner e)) :
    (∑ e ∈ S, w e * x e) ≤ ∑ p ∈ P, tariff p := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to hmap (fun e => w e * x e)]
  apply Finset.sum_le_sum
  intro p hp
  calc
    (∑ e ∈ S.filter (fun e => owner e = p), w e * x e) ≤
        ∑ e ∈ S.filter (fun e => owner e = p), tariff p * x e := by
      apply Finset.sum_le_sum
      intro e he
      obtain ⟨heS, heo⟩ := Finset.mem_filter.mp he
      have hwe : w e ≤ tariff p := by simpa only [heo] using hw e heS
      exact mul_le_mul_of_nonneg_right hwe (hx e heS)
    _ = tariff p * (∑ e ∈ S.filter (fun e => owner e = p), x e) := by
      rw [Finset.mul_sum]
    _ ≤ tariff p * 1 :=
      mul_le_mul_of_nonneg_left (hcap p hp) (htariff p hp)
    _ = tariff p := mul_one _

/-- Constant-tariff specialization for the long reciprocal tail. -/
theorem owner_tail_uniform {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (P : Finset β) (owner : α → β)
    (w x : α → ℝ) (C : ℝ)
    (hmap : ∀ e ∈ S, owner e ∈ P)
    (hx : ∀ e ∈ S, 0 ≤ x e)
    (hcap : ∀ p ∈ P,
      (∑ e ∈ S.filter (fun e => owner e = p), x e) ≤ 1)
    (hC : 0 ≤ C)
    (hw : ∀ e ∈ S, w e ≤ C) :
    (∑ e ∈ S, w e * x e) ≤ (P.card : ℝ) * C := by
  simpa only [Finset.sum_const, nsmul_eq_mul] using
    owner_tail_budget S P owner w x (fun _ => C) hmap hx hcap
      (fun _ _ => hC) hw

#print axioms owner_class_rounding
#print axioms owner_tail_budget
#print axioms owner_tail_uniform

end Erdos1210.SemiprimeRounding
