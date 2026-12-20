module
public import Mathlib

@[expose] public section
open Finset

namespace Erdos460.LocalSieve

def hit (d a n : ℕ) : ℚ := if n ≡ a [MOD d] then 1 else 0
def err (d a n : ℕ) : ℚ := hit d a n - 1 / d
def row (A Y d n : ℕ) : ℚ := ∑ a ∈ Ico A (A+Y), err d a n

theorem residue (X H a : ℕ) {d : ℕ} (hd : 0 < d) :
    |(∑ n ∈ Ico X (X+H), hit d a n) - H / (d : ℚ)| ≤ 1 := by
  let u := ((X : ℚ) - a) / d
  let v := (((X+H : ℕ) : ℚ) - a) / d
  have huv : u ≤ v := div_le_div_of_nonneg_right
    (by push_cast; linarith) (by positivity)
  have h := Nat.Ico_filter_modEq_card X (X+H) hd a
  change (((Ico X (X+H)).filter fun n => n ≡ a [MOD d]).card : ℤ) =
    max (⌈v⌉ - ⌈u⌉) 0 at h
  rw [max_eq_left (sub_nonneg.mpr (Int.ceil_le_ceil huv))] at h
  have e : (∑ n ∈ Ico X (X+H), hit d a n) = (⌈v⌉ : ℚ) - (⌈u⌉ : ℚ) := by
    unfold hit
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast h
  have ev : v = u + H / (d : ℚ) := by
    unfold v u
    push_cast
    ring
  rw [e, abs_le]
  constructor <;> linarith [Int.le_ceil u, Int.le_ceil v, Int.ceil_lt_add_one u,
    Int.ceil_lt_add_one v]

private theorem centered (X H a : ℕ) {d : ℕ} (hd : 0 < d) :
    |∑ n ∈ Ico X (X+H), err d a n| ≤ 1 := by
  unfold err
  rw [sum_sub_distrib, sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul,
    ← mul_div_assoc, mul_one]
  exact residue X H a hd

private theorem joint (X H a b : ℕ) {d e : ℕ} (hd : 0 < d) (he : 0 < e) :
    |(∑ n ∈ Ico X (X+H), hit d a n * hit e b n) -
        (H / (d.lcm e : ℚ)) * hit (d.gcd e) b a| ≤ 1 := by
  by_cases h : a ≡ b [MOD d.gcd e]
  · obtain ⟨r,hr,hs⟩ := Nat.chineseRemainder' h
    have key (n : ℕ) : hit d a n * hit e b n = hit (d.lcm e) r n := by
      have iff : n ≡ r [MOD d.lcm e] ↔ n ≡ a [MOD d] ∧ n ≡ b [MOD e] := by
        rw [← Nat.modEq_and_modEq_iff_modEq_lcm]
        exact ⟨fun ⟨x,y⟩ => ⟨x.trans hr, y.trans hs⟩,
          fun ⟨x,y⟩ => ⟨x.trans hr.symm, y.trans hs.symm⟩⟩
      by_cases h1 : n ≡ a [MOD d] <;> simp [hit, iff, h1]
    simp_rw [key]
    rw [show hit (d.gcd e) b a = 1 from ite_eq_left h, mul_one]
    exact residue X H r (Nat.lcm_pos hd he)
  · have key (n : ℕ) : hit d a n * hit e b n = 0 := by
      unfold hit
      by_cases ha : n ≡ a [MOD d]
      · have hb : ¬ n ≡ b [MOD e] := fun hb =>
          h ((ha.symm.of_dvd (Nat.gcd_dvd_left d e)).trans
            (hb.of_dvd (Nat.gcd_dvd_right d e)))
        rw [ite_eq_right hb, mul_zero]
      · rw [ite_eq_right ha, zero_mul]
    simp only [key, sum_const_zero, show hit (d.gcd e) b a = 0 from ite_eq_right h,
      mul_zero, sub_zero, abs_zero, zero_le_one]

private theorem pair (X H a b : ℕ) {d e : ℕ} (hd : 0 < d) (he : 0 < e) :
    |(∑ n ∈ Ico X (X+H), err d a n * err e b n) -
      (H / (d.lcm e : ℚ)) * err (d.gcd e) b a| ≤ 3 := by
  have eq : (H / (d.lcm e : ℚ)) * (1 / (d.gcd e : ℚ)) =
      (H : ℚ) * (1 / d) * (1 / e) := by
    have mul : (d.gcd e : ℚ) * (d.lcm e : ℚ) = (d : ℚ) * e := by
      exact_mod_cast Nat.gcd_mul_lcm d e
    rw [div_mul_div_comm, mul_comm (d.lcm e : ℚ), mul]
    ring
  have thin {p : ℕ} (hp : 0 < p) {x : ℚ} (hx : |x| ≤ 1) : |x * (1 / p)| ≤ 1 := by
    rw [abs_mul, abs_of_pos (by positivity : (0:ℚ) < 1 / p)]
    calc
      _ ≤ 1 * (1 / (p : ℚ)) := mul_le_mul_of_nonneg_right hx (by positivity)
      _ ≤ 1 := by
        rw [one_mul, div_le_iff₀ (by positivity : (0 : ℚ) < p), one_mul]
        exact_mod_cast (show 1 ≤ p from hp)
  have h₀ := abs_le.mp (joint X H a b hd he)
  have h₁ := abs_le.mp (thin he (residue X H a hd))
  have h₂ := abs_le.mp (thin hd (residue X H b he))
  unfold err
  simp only [sub_mul, mul_sub, sum_sub_distrib, ← sum_mul, ← mul_sum,
    sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul]
  rw [eq]
  apply abs_le.mpr
  simp only [div_eq_mul_inv] at h₁ h₂ h₀ ⊢
  constructor <;> linarith

/-- The main term is charged just once per offset, even for huge moduli
and an arbitrary translate X. The boundary cost is independent of d,e. -/
theorem row_covariance (X H A Y : ℕ) {d e : ℕ} (hd : 0 < d) (he : 0 < e) :
    |∑ n ∈ Ico X (X+H), row A Y d n * row A Y e n| ≤
      (Y : ℚ) * (3 * Y + H / (d.lcm e : ℚ)) := by
  let I := Ico X (X+H)
  let B := Ico A (A+Y)
  let c : ℚ := H / (d.lcm e : ℚ)
  have one (b : ℕ) :
      |∑ n ∈ I, row A Y d n * err e b n| ≤ 3 * (Y : ℚ) + c := by
    have h :
        |(∑ n ∈ I, row A Y d n * err e b n) -
            c * ∑ a ∈ B, err (d.gcd e) b a| ≤ 3 * (Y : ℚ) := by
      unfold row
      simp_rw [sum_mul]
      rw [sum_comm, mul_sum, ← sum_sub_distrib]
      apply le_trans (abs_sum_le_sum_abs _ _)
      apply le_trans (sum_le_sum (fun a _ => pair X H a b hd he))
      rw [sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul, mul_comm]
    have h' : |c * ∑ a ∈ B, err (d.gcd e) b a| ≤ c := by
      have hc : 0 ≤ c := by unfold c; positivity
      rw [abs_mul, abs_of_nonneg hc]
      exact (mul_le_mul_of_nonneg_left (centered A Y b (Nat.gcd_pos_of_pos_left _ hd))
        hc).trans_eq (mul_one _)
    rw [abs_le] at h h' ⊢
    constructor <;> linarith
  change |∑ n ∈ I, row A Y d n * ∑ b ∈ B, err e b n| ≤ (Y : ℚ) * (3 * Y + c)
  simp_rw [mul_sum]
  rw [sum_comm]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply le_trans (sum_le_sum (fun b _ => one b))
  unfold B
  rw [sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul]

/-- A finite second moment bound on any actual interval. The signs are
unrestricted. There are no period-length or independence hypotheses. -/
theorem signed_variance (X H A Y : ℕ) (D : Finset ℕ) (w : ℕ → ℚ)
    (hd : ∀ d ∈ D, 0 < d) :
    (∑ n ∈ Ico X (X+H), (∑ d ∈ D, w d * row A Y d n)^2) ≤
      ∑ d ∈ D, ∑ e ∈ D, |w d * w e| * ((Y : ℚ) * (3 * Y + H / (d.lcm e : ℚ))) := by
  have expan (n : ℕ) : (∑ d ∈ D, w d * row A Y d n)^2 =
      ∑ d ∈ D, ∑ e ∈ D, w d * w e * (row A Y d n * row A Y e n) := by
    rw [sq, sum_mul]
    apply sum_congr rfl
    intro d _
    rw [mul_sum]
    exact sum_congr rfl fun e _ => by ring
  simp_rw [expan]
  rw [sum_comm]
  apply sum_le_sum
  intro d h
  rw [sum_comm]
  apply sum_le_sum
  intro e k
  rw [← mul_sum]
  apply le_trans (le_abs_self _)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (row_covariance X H A Y (hd d h) (hd e k))
    (abs_nonneg _)

#print axioms residue
#print axioms row_covariance
#print axioms signed_variance

end Erdos460.LocalSieve
