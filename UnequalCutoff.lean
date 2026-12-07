module
public import SieveMoments

@[expose] public section
open scoped BigOperators
namespace Erdos460.UnequalCutoff
open Erdos460.SieveMoments

/-- Single-coordinate survival probability when a coordinate may be
inactive. The flag is deliberately general: the actual cutoff rule
q≤d, q>Y is an instance. -/
noncomputable def single (q : ℕ) (active : Bool) : ℝ :=
  if active then ((q:ℝ)-1)/(q:ℝ) else 1

/-- Two offsets can impose zero, one or two forbidden residues. -/
noncomputable def joint (q d e : ℕ) (a b : Bool) : ℝ :=
  if a then
    if b then
      if d%q=e%q then ((q:ℝ)-1)/(q:ℝ) else ((q:ℝ)-2)/(q:ℝ)
    else ((q:ℝ)-1)/(q:ℝ)
  else if b then ((q:ℝ)-1)/(q:ℝ) else 1

noncomputable def bonus (q d e : ℕ) : ℝ :=
  if d%q=e%q then 1+1/((q:ℝ)-1) else 1

theorem single_nonneg {q : ℕ} (hq : 2 ≤ q) (a : Bool) :
    0 ≤ single q a := by
  have h : (2:ℝ) ≤ q := by exact_mod_cast hq
  cases a <;> simp [single] <;> positivity

theorem joint_nonneg {q : ℕ} (hq : 2 ≤ q) (d e : ℕ) (a b : Bool) :
    0 ≤ joint q d e a b := by
  have h : (2:ℝ) ≤ q := by exact_mod_cast hq
  cases a <;> cases b <;> simp [joint] <;> split <;> positivity

theorem bonus_ge_one {q : ℕ} (hq : 2 ≤ q) (d e : ℕ) :
    1 ≤ bonus q d e := by
  have h : (2:ℝ) ≤ q := by exact_mod_cast hq
  unfold bonus
  split
  · have hp : 0 ≤ 1/((q:ℝ)-1) := by positivity
    linarith
  · exact le_rfl

/-- No equal-cutoff assumption. If only one event tests the prime,
the product of its single-coordinate marginals is already exact.
If both test it, only coincident forbidden residues need a bonus. -/
theorem joint_le_single_mul_bonus {q : ℕ} (hq : 2 ≤ q)
    (d e : ℕ) (a b : Bool) :
    joint q d e a b ≤ single q a * single q b * bonus q d e := by
  have hqR : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hnon (a b : Bool) : 0 ≤ single q a * single q b :=
    mul_nonneg (single_nonneg hq a) (single_nonneg hq b)
  have hb := bonus_ge_one hq d e
  cases a <;> cases b
  · simpa [joint,single] using hb
  · have h := mul_le_mul_of_nonneg_left hb (hnon false true)
    simpa [joint,single] using h
  · have h := mul_le_mul_of_nonneg_left hb (hnon true false)
    simpa [joint,single] using h
  · by_cases h : d%q=e%q
    · have hq0 : (q:ℝ) ≠ 0 := by positivity
      have hq1 : (q:ℝ)-1 ≠ 0 := by linarith
      have he : ((q:ℝ)-1)/(q:ℝ) =
          (((q:ℝ)-1)/(q:ℝ))*(((q:ℝ)-1)/(q:ℝ))*(1+1/((q:ℝ)-1)) := by
        field_simp [hq0,hq1] <;> ring
      simpa [joint,single,bonus,h] using he.le
    · have hq0 : (q:ℝ) ≠ 0 := by positivity
      have he : (((q:ℝ)-1)/(q:ℝ))^2-((q:ℝ)-2)/(q:ℝ) = (1/(q:ℝ))^2 := by
        field_simp [hq0] <;> ring
      have hle : ((q:ℝ)-2)/(q:ℝ) ≤ (((q:ℝ)-1)/(q:ℝ))^2 := by
        linarith [sq_nonneg (1/(q:ℝ))]
      simpa [joint,single,bonus,h,pow_two] using hle

/-- Products of the local probabilities satisfy the correlation
majorant for arbitrary independent-coordinate activation rules.
This theorem is deterministic; the finite CRT count interpretation
is a subsequent separate step. -/
theorem joint_product_le (Q : Finset ℕ) (hQ : ∀ q ∈ Q, 2 ≤ q)
    (d e : ℕ) (A B : ℕ → Bool) :
    (∏ q ∈ Q, joint q d e (A q) (B q)) ≤
      (∏ q ∈ Q, single q (A q)) *
      (∏ q ∈ Q, single q (B q)) *
      (∏ q ∈ Q, bonus q d e) := by
  calc
    _ ≤ ∏ q ∈ Q, single q (A q)*single q (B q)*bonus q d e := by
      apply Finset.prod_le_prod₀
      · intro q hq
        exact joint_nonneg (hQ q hq) d e (A q) (B q)
      · intro q hq
        exact joint_le_single_mul_bonus (hQ q hq) d e (A q) (B q)
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]

/-- With e≥d, the congruence bonus is exactly the divisor kernel
already controlled by WeightedDivisorBudget. -/
theorem bonus_product_eq_divisors (Q : Finset ℕ) (d e : ℕ) (hde : d ≤ e) :
    (∏ q ∈ Q, bonus q d e) =
      ∏ q ∈ Q.filter (fun q => q ∣ e-d), (1+1/((q:ℝ)-1)) := by
  rw [Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro q _
  unfold bonus
  have hiff : d%q=e%q ↔ q ∣ e-d := Nat.modEq_iff_dvd' hde
  rw [hiff]

end Erdos460.UnequalCutoff

#print axioms Erdos460.UnequalCutoff.single_nonneg
#print axioms Erdos460.UnequalCutoff.joint_nonneg
#print axioms Erdos460.UnequalCutoff.bonus_ge_one
#print axioms Erdos460.UnequalCutoff.joint_le_single_mul_bonus
#print axioms Erdos460.UnequalCutoff.joint_product_le
#print axioms Erdos460.UnequalCutoff.bonus_product_eq_divisors
