import PrimeShellPath

open Finset
open scoped BigOperators

namespace PrimeShellPath

private theorem sum_linear_deficit (q : ℕ) :
    2*(∑ j ∈ range q, ((q:ℤ)-(j:ℤ))) = (q:ℤ)*((q:ℤ)+1) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have he : (∑ j ∈ range q, ((q:ℤ)+1-(j:ℤ))) =
        (∑ j ∈ range q, ((q:ℤ)-(j:ℤ))) + q := by
      calc
        _ = ∑ j ∈ range q, (((q:ℤ)-(j:ℤ))+1) :=
          Finset.sum_congr rfl (fun _ _ => by ring)
        _ = _ := by simp [Finset.sum_add_distrib]
    simp only [Nat.cast_succ, Finset.sum_range_succ, he]
    linarith only [ih]

/-- Exact packed-gap lower bound in dual cutoff form. For E = Bq+r,
choosing cutoff q gives the sum of the E smallest positive even gaps
with multiplicity at most B, namely Bq(q+1)+2r(q+1). -/
theorem packed_even_gap_dual (T : Finset ℕ) (g : ℕ → ℕ) (B q : ℕ)
    (hcap : ∀ j, (T.filter (fun x => g x = j)).card ≤ B) :
    2*((q:ℤ)+1)*(T.card:ℤ) ≤
      (∑ x ∈ T, 2*((g x:ℤ)+1))+(B:ℤ)*q*((q:ℤ)+1) := by
  let low := T.filter (fun x => g x < q)
  have hsum : (∑ x ∈ T, max 0 ((q:ℤ)-(g x:ℤ))) =
      ∑ x ∈ low, ((q:ℤ)-(g x:ℤ)) := by
    unfold low
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : g x < q
    · rw [ite_eq_left hx, max_eq_right (by omega)]
    · rw [ite_eq_right hx, max_eq_left (by omega)]
  have hmaps : ∀ x ∈ low, g x ∈ range q := by
    intro x hx
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
  have hgrp := Finset.sum_fiberwise_of_maps_to' (s := low) (t := range q) hmaps
      (fun j => (q:ℤ)-(j:ℤ))
  have hbound : (∑ x ∈ T, max 0 ((q:ℤ)-(g x:ℤ))) ≤
      (B:ℤ)*(∑ j ∈ range q, ((q:ℤ)-(j:ℤ))) := by
    rw [hsum, ← hgrp, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hc : (low.filter (fun x => g x = j)).card ≤ B := by
      apply le_trans (Finset.card_le_card _) (hcap j)
      intro x hx
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1,
        (Finset.mem_filter.mp hx).2⟩
    simp only [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc)
      (by have := Finset.mem_range.mp hj; omega)
  have hp : (∑ _x ∈ T, (q:ℤ)+1) ≤
      ∑ x ∈ T, (((g x:ℤ)+1)+max 0 ((q:ℤ)-(g x:ℤ))) := by
    apply Finset.sum_le_sum
    intro x _
    have h := le_max_right (0:ℤ) ((q:ℤ)-(g x:ℤ))
    omega
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib] at hp
  have htri := sum_linear_deficit q
  have htri' := congrArg (fun x : ℤ => (B:ℤ)*x) htri
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  linarith only [hp,hbound,htri']

/-- The positive even gap of every actual internal edge equals
twice one plus its zero-based gap index. -/
def gapIndex (n p : ℕ) : ℕ := (p-pred n p)/2-1

theorem gapIndex_exact {n A p : ℕ} (hA : 3 ≤ A) (hn : 2*A ≤ n)
    (hp : p ∈ targets n A) :
    p-pred n p = 2*(gapIndex n p+1) := by
  obtain ⟨hps,hqA,hqp⟩ := target_mem hp
  have hpA := (shell_mem hps).1
  have hpp := (shell_mem hps).2.2.1
  have hqq := (shell_mem (pred_mem_shell hA hn hp)).2.2.1
  have hpo := hpp.mod_two_eq_one_iff_ne_two.mpr (by omega : p ≠ 2)
  have hqo := hqq.mod_two_eq_one_iff_ne_two.mpr (by omega : pred n p ≠ 2)
  unfold gapIndex
  omega

/-- Every actual offset in a gap bucket spends a distinct prime divisor
of the single translated endpoint, so its cardinality is at most B
whenever A^(B+1)>n. -/
theorem actual_gap_capacity (n A B j : ℕ) (hA : 3 ≤ A) (hn : 2*A ≤ n)
    (hpow : n < A^(B+1)) :
    ((targets n A).filter (fun p => gapIndex n p=j)).card ≤ B := by
  let S := (targets n A).filter (fun p => gapIndex n p=j)
  by_cases hempty : S = ∅
  · change S.card ≤ B
    rw [hempty]
    simp
  · obtain ⟨p,hp⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    have hpT := (Finset.mem_filter.mp hp).1
    have hgap := gapIndex_exact hA hn hpT
    rw [(Finset.mem_filter.mp hp).2] at hgap
    have hps := (target_mem hpT).1
    have hpB := (shell_mem hps).2.1
    have hδ : 2*(j+1) < n := by omega
    let F := S.image (pred n)
    have hFcard : F.card = S.card := by
      apply Finset.card_image_iff.mpr
      intro p hp q hq he
      exact pred_injOn hn ((Finset.mem_filter.mp hp).1) ((Finset.mem_filter.mp hq).1) he
    have hF : ∀ q ∈ F, A ≤ q ∧ q.Prime ∧ q ∣ n-2*(j+1) := by
      intro q hq
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hq
      have hxT := (Finset.mem_filter.mp hx).1
      have hh := gapIndex_exact hA hn hxT
      rw [(Finset.mem_filter.mp hx).2] at hh
      have hxB := (shell_mem (target_mem hxT).1).2.1
      have hq := shell_mem (pred_mem_shell hA hn hxT)
      refine ⟨hq.1,hq.2.2.1,?_⟩
      have hd : pred n x ∣ n-x := Nat.minFac_dvd _
      have he : n-2*(j+1) = (n-x)+pred n x := by
        have hlt := (target_mem hxT).2.2
        omega
      rw [he]
      exact Nat.dvd_add hd (dvd_refl _)
    have hc := gap_power_capacity hδ hF
    rw [hFcard] at hc
    change S.card ≤ B
    by_contra! hb
    have hle : A^(B+1) ≤ A^S.card :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega

/-- Actual prime-shell lower and upper budgets meet in one exact cutoff
inequality. Roots counted here include external blockers as well as rough
offsets; no separation of these populations is asserted. -/
theorem actual_shell_packed (n A B q : ℕ) (hA : 3 ≤ A) (hn : 2*A ≤ n)
    (hpow : n < A^(B+1)) :
    2*((q:ℤ)+1)*((targets n A).card:ℤ) ≤
      (((shell n A).card-(targets n A).card : ℕ):ℤ)*((A:ℤ)-1) +
      (B:ℤ)*q*((q:ℤ)+1) := by
  have hl := packed_even_gap_dual (targets n A) (gapIndex n) B q
    (fun j => actual_gap_capacity n A B j hA hn hpow)
  have he : (∑ p ∈ targets n A, 2*((gapIndex n p:ℤ)+1)) =
      ∑ p ∈ targets n A, ((p:ℤ)-(pred n p:ℤ)) := by
    apply Finset.sum_congr rfl
    intro p hp
    have h := gapIndex_exact hA hn hp
    have hle := (target_mem hp).2.2.le
    omega
  rw [he] at hl
  exact hl.trans (add_le_add_right (actual_shell_budget n A hA hn) _)

end PrimeShellPath

#print axioms PrimeShellPath.packed_even_gap_dual
#print axioms PrimeShellPath.gapIndex_exact
#print axioms PrimeShellPath.actual_gap_capacity
#print axioms PrimeShellPath.actual_shell_packed
