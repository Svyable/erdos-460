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

end Erdos460.SieveMoments
