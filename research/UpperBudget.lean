import research.UpperBand

/-! Finite greedy-free bounds on the upper interval. The pair sum below
can be evaluated without a scan, a blocker assignment or a selected set. -/

namespace Erdos460.Middle
open Finset

/-- Reconstruct the mark from a candidate factor p and hit number j. -/
def hitMark (n p j : ℕ) : ℕ := p * (n / p - j)

/-- The exact unsieved row predicate. Require a genuine positive mark
and its actual least prime, excluding spurious hits from truncated subtraction. -/
def rowIndices (n L D F J p : ℕ) : Finset ℕ :=
  (range J).filter fun j =>
    hitMark n p j ∈ fringe n L D F (Ico 1 n) ∧ (hitMark n p j).minFac = p

noncomputable def rowWeight (n L D F J p : ℕ) : ℝ :=
  ∑ j ∈ rowIndices n L D F J p, 1 / ((n - hitMark n p j : ℕ) : ℝ)

def primesBelow (n : ℕ) : Finset ℕ := (range n).filter Nat.Prime

noncomputable def sieveBill (n L D F B J : ℕ) : ℝ :=
  ∑ p ∈ primesBelow n, if p ≤ B then 0 else rowWeight n L D F J p

theorem hit_reconstruct {m n : ℕ} (hm : m ≤ n) (hne : m ≠ 1) :
    hitMark n m.minFac ((n-m) / m.minFac) = m :=
  (least_pair hm hne).2.1.symm

theorem row_nonneg (n L D F J p : ℕ) : 0 ≤ rowWeight n L D F J p := by
  unfold rowWeight
  exact sum_nonneg (fun _ _ => by positivity)

/-- A fringe mark before the delay cutoff occurs in its own arithmetic row. -/
theorem row_capture {n L D F J m : ℕ} {A : Finset ℕ}
    (h : Admissible n A) (hm : m ∈ fringe n L D F A)
    (he : n-m < J*m.minFac) :
    1 / ((n-m : ℕ) : ℝ) ≤ rowWeight n L D F J m.minFac := by
  obtain ⟨hp,_,ha⟩ := fringe_prime hm
  have hmn := (mem_Ico.mp (h.1 ha)).2
  have hr := hit_reconstruct hmn.le (Nat.minFac_prime_iff.mp hp)
  have hi : (n-m)/m.minFac ∈ rowIndices n L D F J m.minFac := by
    apply mem_filter.mpr
    refine ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul hp.pos).mpr he), ?_⟩
    rw [hr]
    obtain ⟨hs,ht⟩ := mem_filter.mp hm
    exact ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨h.1 ha,(mem_filter.mp hs).2⟩,ht⟩,rfl⟩
  have hle := single_le_sum
    (f := fun j => (1:ℝ) / ((n - hitMark n m.minFac j : ℕ) : ℝ))
    (fun _ _ => by positivity) hi
  rw [hr] at hle
  exact hle

/-- All small primes together cost at most B/L by injectivity.
    The interval Icc 1 B has exactly B natural numbers. -/
theorem small_bill (n L B : ℕ) :
    (∑ p ∈ primesBelow n, if p ≤ B then (1:ℝ) / L else 0) ≤
      (B:ℝ) / L := by
  rw [← sum_filter]
  have hs : ((primesBelow n).filter fun p => p ≤ B) ⊆ Icc 1 B := by
    intro p hp
    obtain ⟨hpn,hpb⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨(mem_filter.mp hpn).2.one_le,hpb⟩
  calc
    _ ≤ ∑ _p ∈ Icc 1 B, (1:ℝ) / L :=
      sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
    _ = _ := by rw [sum_const, nsmul_eq_mul, Nat.card_Icc]; simp [div_eq_mul_inv]

/-- Greedy-free certificate for the whole fringe. Early rows need no
    small-prime or long-delay hypotheses outside their explicit cutoffs. -/
theorem arithmetic_budget {n L D F : ℕ} {A : Finset ℕ}
    (h : Admissible n A) (hl : 0 < L) (B J : ℕ) (hj : 0 < J) :
    weight n (fringe n L D F A) ≤ (B:ℝ) / L +
      (1 / (J:ℝ)) * charge (primesBelow n) + sieveBill n L D F B J := by
  let small := fun p : ℕ => if p ≤ B then (1:ℝ) / L else 0
  let late := fun p : ℕ => (1 / (J:ℝ)) * (1 / (p:ℝ))
  let early := fun p : ℕ => if p ≤ B then (0:ℝ) else rowWeight n L D F J p
  have hs (p : ℕ) : 0 ≤ small p := by unfold small; split <;> positivity
  have hd (p : ℕ) : 0 ≤ late p := by unfold late; positivity
  have hr (p : ℕ) : 0 ≤ early p := by
    unfold early
    split
    · exact le_rfl
    · exact row_nonneg _ _ _ _ _ _
  have hbill : weight n (fringe n L D F A) ≤
      ∑ p ∈ primesBelow n, (small p + late p + early p) := by
    apply fringe_budget h
    · exact fun p _ => add_nonneg (add_nonneg (hs p) (hd p)) (hr p)
    intro m hm
    obtain ⟨hp,_,ha⟩ := fringe_prime hm
    obtain ⟨hm1,hmn⟩ := mem_Ico.mp (h.1 ha)
    have hpos : 0 < m := by omega
    have hml : L ≤ n-m := (mem_filter.mp (mem_filter.mp hm).1).2.1
    refine ⟨mem_filter.mpr ⟨mem_range.mpr ((Nat.minFac_le hpos).trans_lt hmn),hp⟩,?_⟩
    by_cases hb : m.minFac ≤ B
    · have hlow : (1:ℝ) / ((n-m : ℕ) : ℝ) ≤ small m.minFac := by
        unfold small
        rw [ite_eq_left hb]
        exact one_div_le_one_div_of_le (by exact_mod_cast hl) (by exact_mod_cast hml)
      exact hlow.trans ((le_add_of_nonneg_right (hd _)).trans (le_add_of_nonneg_right (hr _)))
    by_cases he : n-m < J*m.minFac
    · have hrow : (1:ℝ) / ((n-m : ℕ) : ℝ) ≤ early m.minFac := by
        unfold early
        rw [ite_eq_right hb]
        exact row_capture h hm he
      exact hrow.trans (le_add_of_nonneg_left (add_nonneg (hs _) (hd _)))
    have hlate : (1:ℝ) / ((n-m : ℕ) : ℝ) ≤ late m.minFac := by
      unfold late
      have hpj : 0 < (J:ℝ) * (m.minFac:ℝ) := by exact_mod_cast Nat.mul_pos hj hp.pos
      have hlarge : J * m.minFac ≤ n-m := le_of_not_gt he
      rw [div_mul_div_comm, one_mul]
      exact one_div_le_one_div_of_le hpj (by exact_mod_cast hlarge)
    exact hlate.trans ((le_add_of_nonneg_left (hs _)).trans (le_add_of_nonneg_right (hr _)))
  rw [sum_add_distrib, sum_add_distrib] at hbill
  unfold charge
  rw [mul_sum]
  exact hbill.trans (add_le_add (add_le_add (small_bill n L B) le_rfl) le_rfl)

/-- The forced lower certificate and arithmetic upper certificate
    hold at the same endpoint in either convention. -/
theorem slice_bounds {n L D F : ℕ} {b : Bool} {A : Finset ℕ}
    (g : Greedy b n A) (hl : 0 < L) (hf : 1 ≤ F)
    (B J : ℕ) (hj : 0 < J) :
    weight n (deepBand n L D F) ≤ weight n (offsetSlice n L D A) ∧
    weight n (offsetSlice n L D A) ≤ weight n (deepBand n L D F) +
      ((B:ℝ) / L + (1 / (J:ℝ)) * charge (primesBelow n) + sieveBill n L D F B J) := by
  rw [upper_split g hf L D]
  constructor
  · apply le_add_of_nonneg_right
    unfold weight
    exact sum_nonneg (fun _ _ => by positivity)
  · exact add_le_add le_rfl (arithmetic_budget g.1 hl B J hj)

/-- Comparing the two scans at *one* n incurs only one error budget. -/
theorem same_endpoint {n L D F : ℕ} {A A' : Finset ℕ}
    (g : Greedy true n A) (g' : Greedy false n A')
    (hl : 0 < L) (hf : 1 ≤ F) (B J : ℕ) (hj : 0 < J) :
    |weight n (offsetSlice n L D A) - weight n (offsetSlice n L D A')| ≤
      (B:ℝ) / L + (1 / (J:ℝ)) * charge (primesBelow n) + sieveBill n L D F B J := by
  obtain ⟨ha, hb⟩ := slice_bounds (D := D) g hl hf B J hj
  obtain ⟨hc, hd⟩ := slice_bounds (D := D) g' hl hf B J hj
  exact abs_le.mpr ⟨by linarith only [ha,hd], by linarith only [hb,hc]⟩

/-- The row with p=13 has a genuine square at j=3. The cutoff is strict. -/
theorem row_controls :
    3 ∈ rowIndices 210 41 41 1 4 13 ∧
    3 ∉ rowIndices 210 41 41 1 3 13 ∧
    17 ∉ rowIndices 210 1 210 5 20 13 ∧
    0 ∉ rowIndices 30 7 7 3 1 23 ∧
    0 ∈ rowIndices 30 7 7 4 1 23 := by
  simp only [rowIndices, fringe, offsetSlice, mem_filter, mem_range, mem_Ico]
  norm_num [hitMark, deepTest]

end Erdos460.Middle

#print axioms Erdos460.Middle.hit_reconstruct
#print axioms Erdos460.Middle.row_nonneg
#print axioms Erdos460.Middle.row_capture
#print axioms Erdos460.Middle.small_bill
#print axioms Erdos460.Middle.arithmetic_budget
#print axioms Erdos460.Middle.row_controls
#print axioms Erdos460.Middle.slice_bounds
#print axioms Erdos460.Middle.same_endpoint
