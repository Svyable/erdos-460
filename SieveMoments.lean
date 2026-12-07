module
public import SieveCounts

@[expose] public section
open scoped BigOperators
namespace Erdos460.SieveMoments
open SieveCounts

/-- Weighted survivor count in a single residue assignment. This also
covers the unweighted witness count by taking w identically one. -/
noncomputable def weightedCount (Q D : Finset ℕ) (w : ℕ → ℝ)
    (x : Q → ℕ) : ℝ := by
  classical
  exact ∑ d ∈ D, if x ∈ surviveOne Q d then w d else 0

theorem surviveOne_subset_assignments (Q : Finset ℕ) (d : ℕ) :
    surviveOne Q d ⊆ assignments Q := by
  intro x hx
  apply Fintype.mem_piFinset.mpr
  intro q
  have h := Fintype.mem_piFinset.mp hx q
  exact (Finset.mem_erase.mp h).2

theorem filter_assignments_surviveOne (Q : Finset ℕ) (d : ℕ) :
    (assignments Q).filter (fun x ↦ x ∈ surviveOne Q d) =
      surviveOne Q d := by
  classical
  ext x
  exact Finset.mem_filter.trans
    ⟨fun h ↦ h.2, fun h ↦ ⟨surviveOne_subset_assignments Q d h,h⟩⟩

theorem filter_assignments_surviveTwo (Q : Finset ℕ) (d e : ℕ) :
    (assignments Q).filter
      (fun x ↦ x ∈ surviveOne Q d ∧ x ∈ surviveOne Q e) =
      surviveTwo Q d e := by
  classical
  rw [surviveTwo_eq_inter]
  ext x
  simp only [Finset.mem_filter, Finset.mem_inter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨surviveOne_subset_assignments Q d h.1,h⟩⟩

/-- Exact weighted first moment, before normalizing by outcome count. -/
theorem sum_weightedCount (Q D : Finset ℕ) (w : ℕ → ℝ) :
    (∑ x ∈ assignments Q, weightedCount Q D w x) =
      ∑ d ∈ D, (surviveOne Q d).card * w d := by
  classical
  unfold weightedCount
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [← Finset.sum_filter, filter_assignments_surviveOne]
  simp [nsmul_eq_mul]

/-- Exact weighted second moment from the two-coordinate intersection
count. No independence assumptions are hidden in this identity. -/
theorem sum_weightedCount_sq (Q D : Finset ℕ) (w : ℕ → ℝ) :
    (∑ x ∈ assignments Q, weightedCount Q D w x ^ 2) =
      ∑ d ∈ D, ∑ e ∈ D, (surviveTwo Q d e).card * (w d * w e) := by
  classical
  calc
    (∑ x ∈ assignments Q, weightedCount Q D w x ^ 2) =
        ∑ x ∈ assignments Q, ∑ d ∈ D, ∑ e ∈ D,
          (if x ∈ surviveOne Q d then w d else 0) *
          (if x ∈ surviveOne Q e then w e else 0) := by
      apply Finset.sum_congr rfl
      intro x _
      unfold weightedCount
      rw [pow_two, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.mul_sum]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      calc
        (∑ x ∈ assignments Q,
          (if x ∈ surviveOne Q d then w d else 0) *
          (if x ∈ surviveOne Q e then w e else 0)) =
            ∑ x ∈ assignments Q,
              if x ∈ surviveOne Q d ∧ x ∈ surviveOne Q e
              then w d * w e else 0 := by
          apply Finset.sum_congr rfl
          intro x _
          by_cases hd : x ∈ surviveOne Q d <;>
            by_cases he : x ∈ surviveOne Q e <;> simp [hd,he]
        _ = _ := by
          rw [← Finset.sum_filter, filter_assignments_surviveTwo]
          simp [nsmul_eq_mul]

/-- The first moment in local product form. -/
theorem sum_weightedCount_product (Q D : Finset ℕ) (w : ℕ → ℝ)
    (hQ : ∀ q ∈ Q, 0 < q) :
    (∑ x ∈ assignments Q, weightedCount Q D w x) =
      (∏ q : Q, ((q.val-1 : ℕ) : ℝ)) * ∑ d ∈ D, w d := by
  classical
  rw [sum_weightedCount, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [card_surviveOne Q d hQ, Nat.cast_prod]


/-- One complete block of a decreasing sequence dominates its final
entry repeated s times. The shift a is arbitrary. -/
theorem decreasing_block_last (f : ℕ → ℝ) (hf : Antitone f)
    (a s : ℕ) :
    (s:ℝ) * f (a+s) ≤ ∑ t ∈ Finset.range s, f (a+t+1) := by
  calc
    (s:ℝ) * f (a+s) = ∑ _t ∈ Finset.range s, f (a+s) := by
      simp [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro t ht
      apply hf
      have h := Finset.mem_range.mp ht
      omega

/-- The sum on the multiples of s is at most 1/s of the whole
initial sum. This is the weighted arithmetic-progression averaging
step; it does not require a constant sequence. -/
theorem decreasing_multiples_block_bound (f : ℕ → ℝ) (hf : Antitone f)
    (s k : ℕ) :
    (s:ℝ) * (∑ j ∈ Finset.range k, f ((j+1)*s)) ≤
      ∑ t ∈ Finset.range (k*s), f (t+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, Nat.succ_mul, Finset.sum_range_add]
    have hblock := decreasing_block_last f hf (k*s) s
    exact add_le_add ih (by simpa [Nat.add_assoc] using hblock)

/-- Finite cutoff version allowing an incomplete final block. -/
theorem decreasing_multiples_cutoff_bound (f : ℕ → ℝ)
    (hf : Antitone f) (hpos : ∀ t, 0 ≤ f t)
    {s h : ℕ} (hs : 0 < s) :
    (s:ℝ) * (∑ j ∈ Finset.range (h/s), f ((j+1)*s)) ≤
      ∑ t ∈ Finset.range h, f (t+1) := by
  calc
    _ ≤ ∑ t ∈ Finset.range ((h/s)*s), f (t+1) :=
      decreasing_multiples_block_bound f hf s (h/s)
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · apply Finset.range_mono
        exact Nat.div_mul_le_self h s
      · intro t _ _
        exact hpos (t+1)

/-- Weighted pair-row bound. Apply to the row following each i of a
decreasing weight sequence, and then sum in i. -/
theorem decreasing_pair_row_bound (w : ℕ → ℝ)
    (hw : Antitone w) (hpos : ∀ t, 0 ≤ w t)
    (i s h : ℕ) (hs : 0 < s) :
    (s:ℝ) * (∑ j ∈ Finset.range (h/s), w i * w (i+(j+1)*s)) ≤
      ∑ t ∈ Finset.range h, w i * w (i+t+1) := by
  have hf : Antitone (fun t : ℕ ↦ w i * w (i+t)) := by
    intro a b hab
    exact mul_le_mul_of_nonneg_left (hw (Nat.add_le_add_left hab i)) (hpos i)
  have hp : ∀ t : ℕ, 0 ≤ w i * w (i+t) := fun t ↦ mul_nonneg (hpos i) (hpos _)
  simpa [Nat.add_assoc] using decreasing_multiples_cutoff_bound
    (fun t ↦ w i * w (i+t)) hf hp (s := s) (h := h) hs

/-- The local noncoincident probability is no larger than the square
of the one-residue survival probability. Cross-multiplication avoids
a division-specific lemma. -/
theorem local_noncoincident_probability (q : ℝ) (hq : 2 < q) :
    (q-2)/q ≤ ((q-1)/q)^2 := by
  have hq0 : q ≠ 0 := by linarith
  have he : ((q-1)/q)^2-(q-2)/q = (1/q)^2 := by
    field_simp
    <;> ring
  linarith [sq_nonneg (1/q)]

/-- Product majorant for any nonnegative local errors; in the sieve
application x(q)=1/(q(q-1)). -/
theorem product_one_add_le_exp_sum {α : Type*} (Q : Finset α) (x : α → ℝ)
    (hx : ∀ a ∈ Q, 0 ≤ x a) :
    (∏ a ∈ Q, (1+x a)) ≤ Real.exp (∑ a ∈ Q, x a) := by
  rw [Real.exp_sum]
  apply Finset.prod_le_prod₀
  · intro a ha
    linarith [hx a ha]
  · intro a _
    simpa only [add_comm] using Real.add_one_le_exp (x a)


end Erdos460.SieveMoments
