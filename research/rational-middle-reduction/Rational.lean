import Cut

namespace CausalCut

/-- Exact floor-to-rational transfer for one positive offset. -/
theorem floor_div_le_rat (K a : Nat) (ha : 0 < a) :
    ((K/a : Nat) : Rat) ≤ (K : Rat)/(a : Rat) := by
  have hapos : (0 : Rat) < (a : Rat) := Rat.natCast_pos.mpr ha
  apply Rat.le_of_mul_le_mul_right ?_ hapos
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hapos)]
  calc
    ((K/a : Nat) : Rat) * (a : Rat) =
        (((K/a)*a : Nat) : Rat) := by simp
    _ ≤ (K : Rat) := Rat.natCast_le_natCast.mpr (Nat.div_mul_le_self K a)

/-- Exact scaled reciprocal floor is bounded by K/a for every
offset, including the zero-offset convention. -/
theorem scaled_term_le_rat (K a : Nat) :
    ((if a = 0 then 0 else K/a : Nat) : Rat) ≤
      (K : Rat) * (if a = 0 then 0 else (1 : Rat)/(a : Rat)) := by
  by_cases ha : a = 0
  · simp [ha]
  · have hap : 0 < a := Nat.pos_of_ne_zero ha
    simpa [ha, Rat.div_def, Rat.mul_assoc] using
      floor_div_le_rat K a hap

/-- An elementary rational pairwise sum inequality; avoids Mathlib. -/
private theorem add_le_add_rat
    {a b c d : Rat} (hac : a ≤ c) (hbd : b ≤ d) :
    a+b ≤ c+d := by
  apply Rat.le_trans
    ((Rat.add_le_add_right).mpr hac)
    ((Rat.add_le_add_left).mpr hbd)

/-- Exact global bridge from executable integer-scaled cost to
the original rational harmonic weight. -/
theorem scaledWeight_le_rat_weight (K : Nat) (xs : List Nat) :
    ((scaledWeight K xs : Nat) : Rat) ≤
      (K : Rat) * weight xs := by
  induction xs with
  | nil =>
    simp [scaledWeight, weight]
  | cons a as ih =>
    have ht := scaled_term_le_rat K a
    unfold scaledWeight weight at *
    simp only [List.map_cons, List.sum_cons, Rat.natCast_add, Rat.mul_add]
    exact add_le_add_rat ht ih

/-- Every reciprocal summand in the anchored weight is nonnegative. -/
theorem rational_weight_term_nonneg (a : Nat) :
    (0 : Rat) ≤ (if a = 0 then 0 else (1 : Rat)/(a : Rat)) := by
  by_cases ha : a = 0
  · simp [ha]
  · have hpos : (0 : Rat) < (a : Rat) :=
      Rat.natCast_pos.mpr (Nat.pos_of_ne_zero ha)
    have hposinv : (0 : Rat) < (a : Rat)⁻¹ :=
      Rat.inv_pos.mpr hpos
    simpa [ha, Rat.div_def] using (Rat.le_of_lt hposinv)

/-- Any filtered set of accepted offsets has no larger rational
reciprocal weight than the original accepted list. This supplies
the correct logical direction Middle(n,Y) -> Anchored(n). -/
theorem rational_weight_filter_le
    (xs : List Nat) (f : Nat → Bool) :
    weight (xs.filter f) ≤ weight xs := by
  induction xs with
  | nil =>
    simp [weight]
  | cons a xs ih =>
    simp only [List.filter_cons]
    cases hf : f a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have ht := rational_weight_term_nonneg a
      have hupper :
          weight xs ≤
          (if a = 0 then 0 else (1 : Rat)/(a : Rat)) + weight xs := by
        have hh : (0:Rat) + weight xs ≤
          (if a = 0 then 0 else (1 : Rat)/(a : Rat)) + weight xs :=
            (Rat.add_le_add_right).mpr ht
        simpa only [Rat.zero_add] using hh
      have hdef : weight (a :: xs) =
          (if a = 0 then 0 else (1 : Rat)/(a : Rat)) + weight xs := by
        simp [weight]
      rw [hdef]
      exact Rat.le_trans ih hupper
    · simp only [↓reduceIte]
      have hdef : weight (a :: xs) =
          (if a = 0 then 0 else (1 : Rat)/(a : Rat)) + weight xs := by
        simp [weight]
      have hdef' : weight (a :: xs.filter f) =
          (if a = 0 then 0 else (1 : Rat)/(a : Rat)) + weight (xs.filter f) := by
        simp [weight]
      rw [hdef, hdef']
      exact (Rat.add_le_add_left).mpr ih

#print axioms rational_weight_term_nonneg
#print axioms rational_weight_filter_le

#print axioms floor_div_le_rat
#print axioms scaled_term_le_rat
#print axioms scaledWeight_le_rat_weight

end CausalCut
