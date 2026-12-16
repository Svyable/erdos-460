module
public import RoughShiftTransport

@[expose] public section

open scoped BigOperators

namespace Erdos460.RoughShiftMemory

/-- The candidates born after moving the endpoint: translated marks
in the newly opened interval, including the old endpoint itself. -/
noncomputable def births (n h : ℕ) : ℝ :=
  weight (n+h) ((roughSet (n+h)).filter fun m => n ≤ m)

/-- The part of the old rough mass no farther than A from its endpoint. -/
noncomputable def nearMass (n A : ℕ) : ℝ :=
  weight n ((roughSet n).filter fun m => n-m ≤ A)

/-- The rest of the old rough mass. -/
noncomputable def farMass (n A : ℕ) : ℝ :=
  weight n ((roughSet n).filter fun m => A < n-m)

private theorem decay {d h A : ℕ} (hd : 0 < d) (hdA : d ≤ A) :
    (1 : ℝ) / ((d+h : ℕ) : ℝ) ≤
      ((A : ℝ) / ((A+h : ℕ) : ℝ)) * (1 / (d : ℝ)) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hA' : (d : ℝ) ≤ A := by exact_mod_cast hdA
  have hApos : (0 : ℝ) < A := hd'.trans_le hA'
  push_cast
  rw [div_mul_div_comm, mul_one]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  simp only [one_mul]
  have hn := mul_le_mul_of_nonneg_right hA' (show (0 : ℝ) ≤ h by positivity)
  nlinarith

/-- A weighted memory bound: near old survivors are discounted, distant
survivors can contribute at most their old mass, and all new mass
is isolated in one segment. No sieve or distribution input. -/
theorem shift_le_births_add_discount (n h A : ℕ) :
    weight (n+h) (roughSet (n+h)) ≤
      births n h + ((A : ℝ) / ((A+h : ℕ) : ℝ)) * nearMass n A + farMass n A := by
  classical
  let old := (roughSet (n+h)).filter (fun m => m < n)
  let near := (roughSet n).filter (fun m => n-m ≤ A)
  let far := (roughSet n).filter (fun m => A < n-m)
  have hsplit : weight (n+h) (roughSet (n+h)) = births n h + weight (n+h) old := by
    unfold births weight
    rw [show (∑ m ∈ (roughSet (n+h)).filter (fun m => n ≤ m),
      (1 : ℝ) / ((n+h-m : ℕ) : ℝ)) + _ = _ +
      (∑ m ∈ (roughSet (n+h)).filter (fun m => n ≤ m),
        (1 : ℝ) / ((n+h-m : ℕ) : ℝ)) from add_comm _ _]
    simpa only [old, not_lt] using
      (Finset.sum_filter_add_sum_filter_not (s := roughSet (n+h))
        (p := fun m => m < n) (f := fun m => (1 : ℝ) / ((n+h-m : ℕ) : ℝ))).symm
  have hsub : old ⊆ roughSet n := fun m hm =>
    RoughShiftTransport.shifted_mem_roughSet_imp (Finset.mem_filter.mp hm).2
      (Finset.mem_filter.mp hm).1
  let c : ℝ := (A : ℝ) / ((A+h : ℕ) : ℝ)
  let f : ℕ → ℝ := fun m => if n-m ≤ A then c * (1 / ((n-m : ℕ) : ℝ))
    else (1 / ((n-m : ℕ) : ℝ))
  have hbound : weight (n+h) old ≤ ∑ m ∈ roughSet n, f m := by
    unfold weight
    calc
      _ ≤ ∑ m ∈ old, f m := by
        apply Finset.sum_le_sum
        intro m hm
        have hmn := (Finset.mem_filter.mp hm).2
        have he : n+h-m = (n-m)+h := by omega
        rw [he]
        by_cases hh : n-m ≤ A
        · simpa only [f, c, hh, ite_true] using (decay (h := h) (by omega : 0 < n-m) hh)
        · simp only [f, hh, ite_false]
          exact one_div_le_one_div_of_le (by exact_mod_cast (show 0<n-m by omega))
            (by exact_mod_cast (by omega : n-m ≤ n-m+h))
      _ ≤ ∑ m ∈ roughSet n, f m := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro m _ _
        dsimp [f]
        split <;> positivity
  have hf : (∑ m ∈ roughSet n, f m) = c * nearMass n A + farMass n A := by
    simp only [nearMass, farMass, weight, Finset.mul_sum, Finset.sum_filter]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro m _
    by_cases hm : n-m ≤ A
    · simp only [f, hm, Nat.not_lt.mpr hm, ite_true, ite_false, add_zero]
    · simp only [f, hm, Nat.lt_of_not_ge hm, ite_true, ite_false, mul_zero, zero_add]
  rw [hsplit]
  rw [hf] at hbound
  change weight (n+h) old ≤ c * nearMass n A + farMass n A at hbound
  change births n h + weight (n+h) old ≤ births n h + c * nearMass n A + farMass n A
  linarith

/-- Conversely, a later value not paid by births or the discounted
earlier total forces a positive amount in the earlier far band.
Taking h=A gives the clean doubling-scale test. -/
theorem half_farMass_forced_by_shift (n A : ℕ) (hA : 0 < A) :
    2 * (weight (n+A) (roughSet (n+A)) - births n A) - weight n (roughSet n)
      ≤ farMass n A := by
  classical
  have hsplit : nearMass n A + farMass n A = weight n (roughSet n) := by
    unfold nearMass farMass weight
    simpa only [not_le] using
      (Finset.sum_filter_add_sum_filter_not (s := roughSet n)
        (p := fun m => n-m ≤ A) (f := fun m => (1 : ℝ) / ((n-m : ℕ) : ℝ)))
  have hc : (A : ℝ) / ((A+A : ℕ) : ℝ) = 1/2 := by
    have ha : (0 : ℝ) < A := by exact_mod_cast hA
    rw [Nat.cast_add]
    field_simp
    ring
  have hb := shift_le_births_add_discount n A A
  rw [hc] at hb
  linarith

end Erdos460.RoughShiftMemory

#print axioms Erdos460.RoughShiftMemory.shift_le_births_add_discount
#print axioms Erdos460.RoughShiftMemory.half_farMass_forced_by_shift
