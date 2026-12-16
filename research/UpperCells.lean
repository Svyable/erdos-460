import research.UpperBudget

/-! Exact arithmetic and finite majorization for the two-variable sieve.
There is no discrepancy assumption in these identities. -/

namespace Erdos460.Middle
open Finset

/-- The two digits in the remainder modulo b*e. -/
theorem cell_digits (n : ℕ) {b e : ℕ} (hb : 0 < b) (he : 0 < e) :
    n % (b*e) = n%b + b*((n/b)%e) := by
  have hlo := Nat.mod_lt n hb
  have hhi := Nat.mul_le_mul_left b (Nat.succ_le_of_lt (Nat.mod_lt (n/b) he))
  rw [Nat.mul_succ] at hhi
  have ht : n%b + b*((n/b)%e) < b*e := by omega
  have hx : n = n%b + b*((n/b)%e) + (b*e)*((n/b)/e) := by
    calc
      n = n%b + b*(n/b) := (Nat.mod_add_div n b).symm
      _ = n%b + b*((n/b)%e + e*((n/b)/e)) :=
        congrArg (fun y => n%b + b*y) (Nat.mod_add_div (n/b) e).symm
      _ = _ := by ring
  exact (congrArg (fun x => x % (b*e)) hx).trans
    ((Nat.add_mul_mod_self_left _ _ _).trans (Nat.mod_eq_of_lt ht))

/-- Coefficient e need not be coprime to b. A half-open lower-digit
    interval and one quotient class become a single half-open interval. -/
theorem cofactor_cell {n b e j l u : ℕ} (hb : 0 < b) (he : 0 < e)
    (hj : j ≤ n/b) (hu : u ≤ b) :
    (e ∣ n/b-j ∧ l ≤ n%b ∧ n%b < u) ↔
      (b*(j%e)+l ≤ n%(b*e) ∧ n%(b*e) < b*(j%e)+u) := by
  rw [cell_digits n hb he, ← Nat.modEq_iff_dvd' hj]
  change (j%e = (n/b)%e ∧ _ ∧ _) ↔ _
  have hm := Nat.mod_lt n hb
  constructor
  · rintro ⟨h,hl,hr⟩
    rw [h]
    omega
  intro h
  have eq : j%e = (n/b)%e := by
    rcases lt_trichotomy (j%e) ((n/b)%e) with hlt | heq | hgt
    · have hmul := Nat.mul_le_mul_left b (Nat.succ_le_of_lt hlt)
      rw [Nat.mul_succ] at hmul
      omega
    · exact heq
    · have hmul := Nat.mul_le_mul_left b (Nat.succ_le_of_lt hgt)
      rw [Nat.mul_succ] at hmul
      omega
  rw [eq] at h
  exact ⟨eq,by omega,by omega⟩

/-- A label specifies a divisor of b and a divisor of its cofactor. -/
def cellHit (n j b : ℕ) (s : ℕ × ℕ) : Prop :=
  s.1 ∣ b ∧ s.2 ∣ n/b-j

instance (n j b : ℕ) (s : ℕ × ℕ) : Decidable (cellHit n j b s) := by
  unfold cellHit
  infer_instance

theorem cell_intersection (n j b : ℕ) (s t : ℕ × ℕ) :
    (cellHit n j b s ∧ cellHit n j b t) ↔
    cellHit n j b (Nat.lcm s.1 t.1, Nat.lcm s.2 t.2) := by
  constructor
  · rintro ⟨⟨hs,hs'⟩,⟨ht,ht'⟩⟩
    exact ⟨Nat.lcm_dvd hs ht, Nat.lcm_dvd hs' ht'⟩
  rintro ⟨h,k⟩
  exact ⟨⟨dvd_trans (Nat.dvd_lcm_left _ _) h,dvd_trans (Nat.dvd_lcm_left _ _) k⟩,
    ⟨dvd_trans (Nat.dvd_lcm_right _ _) h,dvd_trans (Nat.dvd_lcm_right _ _) k⟩⟩

def cellCount (n j : ℕ) (X : Finset ℕ) (s : ℕ × ℕ) : ℕ :=
  (X.filter fun b => cellHit n j b s).card

/-- Expand the square and exchange finite sums. The weights can have
    either sign. -/
theorem cell_square (n j : ℕ) (X : Finset ℕ) (S : Finset (ℕ × ℕ))
    (w : ℕ × ℕ → ℝ) :
    (∑ b ∈ X, (∑ s ∈ S, if cellHit n j b s then w s else 0)^2) =
    ∑ s ∈ S, ∑ t ∈ S, w s * w t *
      (cellCount n j X (Nat.lcm s.1 t.1, Nat.lcm s.2 t.2) : ℝ) := by
  simp only [sq, sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  let z := (Nat.lcm s.1 t.1, Nat.lcm s.2 t.2)
  calc
    _ = ∑ b ∈ X, if cellHit n j b z then w s * w t else 0 := by
      apply sum_congr rfl
      intro b _
      have h : cellHit n j b z ↔ (cellHit n j b s ∧ cellHit n j b t) :=
        (cell_intersection n j b s t).symm
      by_cases hs : cellHit n j b s <;> by_cases ht : cellHit n j b t <;>
        simp [h,hs,ht]
    _ = _ := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      exact mul_comm _ _

/-- S has unit weight at (1,1). At each target b no other label
    divides both coordinates. The count outside the target is unrestricted. -/
theorem cell_majorant (n j : ℕ) (X T : Finset ℕ) (S : Finset (ℕ × ℕ))
    (w : ℕ × ℕ → ℝ) (hsub : T ⊆ X) (h1 : (1,1) ∈ S) (hw : w (1,1) = 1)
    (hfree : ∀ b ∈ T, ∀ s ∈ S, cellHit n j b s → s = (1,1)) :
    (T.card : ℝ) ≤ ∑ s ∈ S, ∑ t ∈ S, w s * w t *
      (cellCount n j X (Nat.lcm s.1 t.1, Nat.lcm s.2 t.2) : ℝ) := by
  rw [← cell_square]
  calc
    _ = ∑ _b ∈ T, (1:ℝ) := by simp
    _ ≤ ∑ b ∈ T, (∑ s ∈ S, if cellHit n j b s then w s else 0)^2 := by
      apply sum_le_sum
      intro b hb
      rw [sum_eq_single_of_mem (1,1) h1]
      · simp [cellHit,hw]
      intro s hs hne
      exact ite_eq_right (fun h => hne (hfree b hb s hs h))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)

/-- Every nonunit coordinate of a hitting label would be a divisor of
    the reconstructed mark strictly below its least prime. -/
theorem row_cell_free {n L D F J j b : ℕ} {s : ℕ × ℕ}
    (hr : j ∈ rowIndices n L D F J b)
    (hs : 0 < s.1 ∧ s.1 < b ∧ 0 < s.2 ∧ s.2 < b)
    (hit : cellHit n j b s) : s = (1,1) := by
  have hmin : (hitMark n b j).minFac = b := (mem_filter.mp hr).2.2
  have unit (d : ℕ) (hd : 0 < d) (hlt : d < b) (hdv : d ∣ hitMark n b j) :
      d = 1 := by
    by_contra hne
    have hle := Nat.minFac_le_of_dvd (show 2 ≤ d by omega) hdv
    omega
  exact Prod.ext (unit s.1 hs.1 hs.2.1 (Nat.dvd_mul_right_of_dvd hit.1 _))
    (unit s.2 hs.2.2.1 hs.2.2.2 (Nat.dvd_mul_left_of_dvd hit.2 _))

/-- Count actual rows at one index within any block X. X itself need
    not consist of primes and the label cutoffs need not coincide. -/
theorem row_cell_bound (n L D F J j : ℕ) (X : Finset ℕ)
    (S : Finset (ℕ × ℕ)) (w : ℕ × ℕ → ℝ)
    (h1 : (1,1) ∈ S) (hw : w (1,1) = 1)
    (hs : ∀ b ∈ X, ∀ s ∈ S, 0 < s.1 ∧ s.1 < b ∧ 0 < s.2 ∧ s.2 < b) :
    ((X.filter fun b => j ∈ rowIndices n L D F J b).card : ℝ) ≤
      ∑ s ∈ S, ∑ t ∈ S, w s * w t *
        (cellCount n j X (Nat.lcm s.1 t.1, Nat.lcm s.2 t.2) : ℝ) := by
  apply cell_majorant n j X _ S w (filter_subset _ _) h1 hw
  intro b hb s hS hit
  obtain ⟨hx,hr⟩ := mem_filter.mp hb
  exact row_cell_free hr (hs b hx s hS) hit

end Erdos460.Middle

#print axioms Erdos460.Middle.cell_digits
#print axioms Erdos460.Middle.cofactor_cell
#print axioms Erdos460.Middle.cell_intersection
#print axioms Erdos460.Middle.cell_square
#print axioms Erdos460.Middle.cell_majorant
#print axioms Erdos460.Middle.row_cell_free
#print axioms Erdos460.Middle.row_cell_bound
