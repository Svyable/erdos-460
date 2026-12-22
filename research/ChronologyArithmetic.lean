import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

/-! Chronological contraction for prime probes.  All sums are over the
actual (not rounded) normalized return weights. -/
open Finset
namespace Erdos460.Chronology

noncomputable def slots (x : ℝ) (r J : ℕ) : ℝ :=
  ∑ j ∈ range J, if (j+1)%3 = r then 0 else 1/(x+(j:ℝ)+1)

private theorem log_midpoint {x h : ℝ} (hx : 0 < x) (hh : 0 ≤ h) :
    h/(x+h/2) ≤ Real.log (x+h)-Real.log x := by
  have t := Real.le_log_one_add_of_nonneg (div_nonneg hh hx.le)
  rw [show 1+h/x=(x+h)/x by field_simp,
      Real.log_div (by positivity) hx.ne'] at t
  convert t using 1
  field_simp
  ring

private theorem triple_integral {x : ℝ} (hx : 0 < x) :
    1/(x+1)+1/(x+2) ≤ (2/3:ℝ)*(Real.log (x+3)-Real.log x) := by
  have h1 := log_midpoint hx (show (0:ℝ) ≤ 3/2 by norm_num)
  have h2 := log_midpoint (show 0 < x+3/2 by positivity) (show (0:ℝ) ≤ 3/2 by norm_num)
  have e : 1/(x+1)+1/(x+2) ≤ 1/(x+3/4)+1/(x+9/4) := by
    have eq : 1/(x+3/4)+1/(x+9/4)-(1/(x+1)+1/(x+2)) =
        5*(2*x+3)/((x+1)*(x+2)*(4*x+3)*(4*x+9)) := by
      field_simp
      ring
    have nonneg : 0 ≤ 5*(2*x+3)/((x+1)*(x+2)*(4*x+3)*(4*x+9)) := by positivity
    linarith
  have eq1 : (3/2:ℝ)/(x+(3/2)/2) = (3/2)*(1/(x+3/4)) := by ring_nf
  have eq2 : (3/2:ℝ)/(x+3/2+(3/2)/2) = (3/2)*(1/(x+9/4)) := by ring_nf
  rw [eq1] at h1
  rw [eq2,show x+3/2+3/2=x+3 by ring] at h2
  linarith

private theorem slots_succ (x : ℝ) (r J : ℕ) :
    slots x r (J+1) = slots x r J + (if (J+1)%3=r then 0 else 1/(x+(J:ℝ)+1)) := by
  simp only [slots,sum_range_succ]

private theorem triple_step {x : ℝ} (hx : 0 < x) (r : ℕ) (hr : r < 3) (k : ℕ) :
    slots x r (3*(k+1)) ≤ slots x r (3*k) +
      (2/3:ℝ)*(Real.log (x+3*(k:ℝ)+3)-Real.log (x+3*(k:ℝ))) := by
  rw [show 3*(k+1)=3*k+1+1+1 by omega, slots_succ,slots_succ,slots_succ]
  have t := triple_integral (show 0 < x+3*(k:ℝ) by positivity)
  have m1 : (3*k+1)%3=1 := by omega
  have m2 : (3*k+1+1)%3=2 := by omega
  have m3 : (3*k+1+1+1)%3=0 := by omega
  have a : 1/(x+3*(k:ℝ)+3) ≤ 1/(x+3*(k:ℝ)+2) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have b : 1/(x+3*(k:ℝ)+3) ≤ 1/(x+3*(k:ℝ)+1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  interval_cases r <;> simp [m1,m2,m3] <;> ring_nf at * <;> linarith

theorem complete_slots {x : ℝ} (hx : 0 < x) (r : ℕ) (hr : r < 3) (k : ℕ) :
    slots x r (3*k) ≤ (2/3:ℝ)*(Real.log (x+3*(k:ℝ))-Real.log x) := by
  induction k with
  | zero => simp [slots]
  | succ k ih =>
    have t := triple_step hx r hr k
    push_cast
    rw [show x+3*((k:ℝ)+1)=x+3*k+3 by ring]
    linarith

theorem log_cap : Real.log (92/5:ℝ) ≤ 117/40 := by
  rw [show (92/5:ℝ)=2^4*(23/20) by norm_num,Real.log_mul (by positivity) (by positivity),
    Real.log_pow]
  have h := Real.log_le_sub_one_of_pos (by norm_num : 0 < (23/20:ℝ))
  have h2 := Real.log_two_lt_d9
  linarith

private def ratSlots (J r : ℕ) : ℚ :=
  ∑ j ∈ range J, if (j+1)%3=r then 0 else 1/((J:ℚ)/17+(j:ℚ)+1)

-- Exact finite table, including every incomplete residue block near the seam.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem small_table :
    ∀ J : Fin 85, ∀ r : Fin 3, 7 ≤ J.val → ratSlots J.val r.val ≤ 39/20 := by
  decide +kernel

theorem slots_bound {x : ℝ} (hx : 0 < x) (r J : ℕ) (hr : r < 3)
    (hJ : 7 ≤ J) (h : (J:ℝ) ≤ 17*x) : slots x r J ≤ 39/20 := by
  have xlo : (J:ℝ)/17 ≤ x := by linarith
  by_cases small : J < 85
  · have z := small_table ⟨J,small⟩ ⟨r,hr⟩ hJ
    have cast : slots ((J:ℝ)/17) r J ≤ 39/20 := by
      have t : ((ratSlots J r : ℚ):ℝ) ≤ ((39/20:ℚ):ℝ) := by exact_mod_cast z
      rw [show ((ratSlots J r : ℚ):ℝ) = slots ((J:ℝ)/17) r J by
        unfold ratSlots slots
        rw [Rat.cast_sum]
        apply sum_congr rfl
        intro j _
        split <;> simp_all] at t
      norm_num at t
      exact t
    apply le_trans _ cast
    unfold slots
    apply sum_le_sum
    intro j _
    split
    · rfl
    · apply one_div_le_one_div_of_le (by positivity)
      linarith
  · let k := (J+2)/3
    have pad : J ≤ 3*k := by unfold k; omega
    have top : 3*k ≤ J+2 := by unfold k; omega
    have c : slots x r J ≤ slots x r (3*k) := by
      unfold slots
      apply sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr pad)
      intros
      split <;> positivity
    have u := c.trans (complete_slots hx r hr k)
    have v : x+3*(k:ℝ) ≤ (92/5)*x := by
      have topR : 3*(k:ℝ) ≤ J+2 := by exact_mod_cast top
      have jlarge : (85:ℝ) ≤ J := by exact_mod_cast (by omega : 85≤J)
      linarith
    have logBound : Real.log (x+3*(k:ℝ))-Real.log x ≤ Real.log (92/5) := by
      rw [← Real.log_div (by positivity) hx.ne']
      apply Real.log_le_log (by positivity)
      exact (div_le_iff₀ hx).mpr (by linarith)
    linarith [log_cap]

theorem all_slots {x : ℝ} (hx : 0 < x) (J : ℕ) :
    (∑ j ∈ range J, 1/(x+(j:ℝ)+1)) ≤ Real.log (x+(J:ℝ))-Real.log x := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_range_succ]
    push_cast
    have xp : 0 < x+(J:ℝ) := by positivity
    have yp : 0 < x+(J:ℝ)+1 := by positivity
    have t := Real.one_sub_inv_le_log_of_pos (div_pos yp xp)
    rw [Real.log_div yp.ne' xp.ne'] at t
    have e : 1-((x+(J:ℝ)+1)/(x+(J:ℝ)))⁻¹ = 1/(x+(J:ℝ)+1) := by
      rw [inv_div]
      field_simp
      ring
    rw [e] at t
    rw [show x+((J:ℝ)+1)=x+J+1 by ring]
    linarith

/- The one-residue relaxation at ratio nineteen is no longer contractive.
This is not an actual prime or greedy witness. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ratio19_fails :
    (39/20:ℚ) < ∑ j ∈ range 100,
      if (j+1)%3=0 then 0 else 1/((100:ℚ)/18+(j:ℚ)+1) := by
  decide +kernel

end Erdos460.Chronology
#print axioms Erdos460.Chronology.complete_slots
#print axioms Erdos460.Chronology.slots_bound

#print axioms Erdos460.Chronology.ratio19_fails
