import research.StrictCore

/-! The arithmetic row bill pays for ALL near-rough fringe marks,
including rejected ones. No owner injectivity or admissibility of the
arithmetic candidate set is needed. This widens the existing upper-band
reduction; the analytic bound on the bill remains a separate obligation. -/

namespace Erdos460.Middle
open Finset

def relaxedTest (n J m : ℕ) : Prop :=
  m = 1 ∨ n-m < J*m.minFac

instance (n J m : ℕ) : Decidable (relaxedTest n J m) := by
  unfold relaxedTest
  infer_instance

def relaxedBand (n L D J : ℕ) : Finset ℕ :=
  (offsetSlice n L D (Ico 1 n)).filter (relaxedTest n J)

def windowFringe (n L D F B J : ℕ) : Finset ℕ :=
  (fringe n L D F (Ico 1 n)).filter
    fun m => B < m.minFac ∧ n-m < J*m.minFac

def billCells (n L D F B J : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  ((primesBelow n).filter fun p => B < p).sigma (rowIndices n L D F J)

def cellCode (n m : ℕ) : Σ _ : ℕ, ℕ :=
  ⟨m.minFac,(n-m)/m.minFac⟩

theorem cellCode_mem {n L D F B J m : ℕ}
    (hm : m ∈ windowFringe n L D F B J) :
    cellCode n m ∈ billCells n L D F B J := by
  obtain ⟨hfr,hB,hJ⟩ := mem_filter.mp hm
  obtain ⟨hp,_,hi⟩ := fringe_prime hfr
  have hI := mem_Ico.mp hi
  have hr := hit_reconstruct hI.2.le (Nat.minFac_prime_iff.mp hp)
  unfold cellCode billCells
  apply mem_sigma.mpr
  refine ⟨mem_filter.mpr ⟨?_,hB⟩,?_⟩
  · exact mem_filter.mpr
      ⟨mem_range.mpr ((Nat.minFac_le (by omega : 0<m)).trans_lt hI.2),hp⟩
  · unfold rowIndices
    exact mem_filter.mpr
      ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul hp.pos).mpr hJ),by rw [hr]; exact ⟨hfr,rfl⟩⟩

theorem cellCode_injOn (n L D F B J : ℕ) :
    Set.InjOn (cellCode n) (windowFringe n L D F B J : Set ℕ) := by
  intro m hm k hk he
  have hfr := (mem_filter.mp hm).1
  have hfr' := (mem_filter.mp hk).1
  obtain ⟨hp,_,hi⟩ := fringe_prime hfr
  obtain ⟨hq,_,hi'⟩ := fringe_prime hfr'
  have hr := hit_reconstruct (mem_Ico.mp hi).2.le (Nat.minFac_prime_iff.mp hp)
  have hr' := hit_reconstruct (mem_Ico.mp hi').2.le (Nat.minFac_prime_iff.mp hq)
  have he' := congrArg (fun z : Σ _ : ℕ, ℕ => hitMark n z.1 z.2) he
  change hitMark n m.minFac ((n-m)/m.minFac) =
    hitMark n k.minFac ((n-k)/k.minFac) at he'
  exact hr.symm.trans (he'.trans hr')

/-- Each actual arithmetic cell reconstructs a unique genuine mark and
its exact quotient index; no duplicate weights survive the encoding. -/
theorem billCells_image_eq (n L D F B J : ℕ) :
    (windowFringe n L D F B J).image (cellCode n) =
      billCells n L D F B J := by
  apply Subset.antisymm
  · intro z hz
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hz
    exact cellCode_mem hm
  · rintro ⟨p,j⟩ hz
    have hc := mem_sigma.mp hz
    have hpB := mem_filter.mp hc.1
    have hp := (mem_filter.mp hpB.1).2
    have hj := mem_filter.mp hc.2
    have hJ := mem_range.mp hj.1
    have hfr := hj.2.1
    have hmin := hj.2.2
    let m := hitMark n p j
    have hI := mem_Ico.mp (fringe_prime hfr).2.2
    have hdiv : p ∣ m := dvd_mul_right _ _
    have hq := quotient_index hI.2.le hp.pos hdiv
    have hmp : m/p = n/p-j := by
      dsimp [m,hitMark]
      rw [Nat.mul_comm, Nat.mul_div_cancel _ hp.pos]
    have hjle : j ≤ n/p := by
      by_contra h
      have hz' : n/p-j=0 := by omega
      have hm0 : m=0 := by simp [m,hitMark,hz']
      omega
    have hidx : (n-m)/p=j := by omega
    have hlt : n-m < J*p := (Nat.div_lt_iff_lt_mul hp.pos).mp (by rw [hidx]; exact hJ)
    have hm : m ∈ windowFringe n L D F B J := by
      apply mem_filter.mpr
      refine ⟨hfr,?_⟩
      change m.minFac = p at hmin
      rw [hmin]
      exact ⟨hpB.2,hlt⟩
    apply mem_image.mpr
    refine ⟨m,hm,?_⟩
    unfold cellCode
    rw [hmin,hidx]

theorem billCells_sum (n L D F B J : ℕ) :
    (∑ z ∈ billCells n L D F B J,
      1 / ((n-hitMark n z.1 z.2 : ℕ) : ℝ)) =
      sieveBill n L D F B J := by
  unfold billCells sieveBill rowWeight
  rw [sum_sigma, sum_filter]
  apply sum_congr rfl
  intro p _
  by_cases hp : p ≤ B
  · simp [hp,not_lt.mpr hp]
  · simp [hp,lt_of_not_ge hp]

/-- Unlike arithmetic_budget, this pays for an arithmetic set that
can have many marks sharing a prime. Distinct (p,j) cells suffice. -/
theorem entire_window_fringe_identity (n L D F B J : ℕ) :
    weight n (windowFringe n L D F B J) = sieveBill n L D F B J := by
  let U := windowFringe n L D F B J
  have he : weight n U =
      ∑ z ∈ U.image (cellCode n), 1 / ((n-hitMark n z.1 z.2 : ℕ) : ℝ) := by
    rw [sum_image (f := fun z : Σ _ : ℕ, ℕ =>
      (1:ℝ)/((n-hitMark n z.1 z.2 : ℕ):ℝ)) (cellCode_injOn n L D F B J)]
    unfold weight
    apply sum_congr rfl
    intro m hm
    obtain ⟨hp,_,hi⟩ := fringe_prime (mem_filter.mp hm).1
    have hr := hit_reconstruct (mem_Ico.mp hi).2.le (Nat.minFac_prime_iff.mp hp)
    simp only [cellCode,hr]
  rw [he,show U.image (cellCode n) = billCells n L D F B J from
    billCells_image_eq n L D F B J]
  exact billCells_sum n L D F B J


theorem entire_window_fringe_budget (n L D F B J : ℕ) :
    weight n (windowFringe n L D F B J) ≤ sieveBill n L D F B J :=
  (entire_window_fringe_identity n L D F B J).le

theorem deep_subset_relaxed {n L D F J : ℕ} (hF : 1 ≤ F) (hJ : 1 ≤ J) :
    deepBand n L D F ⊆ relaxedBand n L D J := by
  intro m hm
  obtain ⟨hs,hd⟩ := mem_filter.mp hm
  apply mem_filter.mpr
  refine ⟨hs,?_⟩
  rcases hd with he | hp
  · exact Or.inl he
  · right
    have ha : n-m ≤ F*(n-m) := by
      simpa only [one_mul] using Nat.mul_le_mul_right (n-m) hF
    have hb : m.minFac ≤ J*m.minFac := by
      simpa only [one_mul] using Nat.mul_le_mul_right m.minFac hJ
    exact (ha.trans_lt hp).trans_le hb

/-- With L >= J*B, the omitted small-prime rows cannot lie in the relaxed
band. Hence its entire difference from the deep band is captured. -/
theorem relaxed_sdiff_eq {n L D F B J : ℕ} (hLB : J*B ≤ L) :
    relaxedBand n L D J \ deepBand n L D F = windowFringe n L D F B J := by
  ext m
  constructor
  · intro hm
    obtain ⟨hr,hnd⟩ := mem_sdiff.mp hm
    obtain ⟨hs,ht⟩ := mem_filter.mp hr
    have hn : ¬ deepTest n F m := fun h => hnd (mem_filter.mpr ⟨hs,h⟩)
    have hJm : n-m < J*m.minFac := by
      rcases ht with he | he
      · exact False.elim (hn (Or.inl he))
      · exact he
    have hL := (mem_filter.mp hs).2.1
    have hB : B < m.minFac := by
      by_contra hh
      have hmul := Nat.mul_le_mul_left J (le_of_not_gt hh)
      omega
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hs,hn⟩,hB,hJm⟩
  · intro hm
    obtain ⟨hfr,_,hJm⟩ := mem_filter.mp hm
    obtain ⟨hs,hn⟩ := mem_filter.mp hfr
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨hs,Or.inr hJm⟩,?_⟩
    intro hd
    exact hn (mem_filter.mp hd).2

theorem relaxed_band_bounds {n L D F B J : ℕ}
    (hF : 1 ≤ F) (hJ : 1 ≤ J) (hLB : J*B ≤ L) :
    weight n (deepBand n L D F) ≤ weight n (relaxedBand n L D J) ∧
    weight n (relaxedBand n L D J) ≤
      weight n (deepBand n L D F) + sieveBill n L D F B J := by
  have hs := deep_subset_relaxed (n := n) (L := L) (D := D) hF hJ
  have hsplit : weight n (relaxedBand n L D J) =
      weight n (windowFringe n L D F B J) + weight n (deepBand n L D F) := by
    rw [← relaxed_sdiff_eq hLB]
    unfold weight
    exact (sum_sdiff hs).symm
  constructor
  · unfold weight
    exact sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
  · rw [hsplit,add_comm (weight n (windowFringe n L D F B J)) (weight n (deepBand n L D F))]
    exact add_le_add_left (entire_window_fringe_budget n L D F B J) _

/-- The same analytic error budget from UpperBudget controls the relaxed
arithmetic band against either actual greedy convention at the SAME n. -/
theorem relaxed_slice_error {n L D F B J : ℕ} {b : Bool} {A : Finset ℕ}
    (g : Greedy b n A) (hL : 0<L) (hF : 1≤F) (hJ : 1≤J)
    (hLB : J*B ≤ L) :
    |weight n (offsetSlice n L D A) - weight n (relaxedBand n L D J)| ≤
      (B:ℝ)/L + (1/(J:ℝ))*charge (primesBelow n) + sieveBill n L D F B J := by
  obtain ⟨ha,hb⟩ := slice_bounds (D := D) g hL hF B (show 0<J by omega)
  obtain ⟨hc,hd⟩ := relaxed_band_bounds (n := n) (L := L) (D := D) (F := F) (B := B) (J := J) hF hJ hLB
  have hnon : 0 ≤ charge (primesBelow n) := by
    unfold charge
    exact sum_nonneg (fun _ _ => by positivity)
  have hsmall : 0 ≤ (B:ℝ)/L := by positivity
  have hlate : 0 ≤ (1/(J:ℝ))*charge (primesBelow n) := by positivity
  exact abs_le.mpr ⟨by linarith only [ha,hd,hsmall,hlate],by linarith only [hb,hc]⟩

/-- The relaxed cutoff is strict, includes rejected marks, and is not a
pointwise subset of the greedy marks. These are arithmetic controls. -/
theorem relaxed_controls :
    2 ∈ relaxedBand 5 3 3 3 ∧
    2 ∉ deepBand 5 3 3 1 ∧
    2 ∈ windowFringe 5 3 3 1 1 3 ∧
    3 ∉ relaxedBand 9 6 6 2 ∧
    3 ∈ relaxedBand 9 6 6 3 ∧
    1 ∈ relaxedBand 5 4 4 1 := by
  decide

noncomputable def relaxedMiddleCore (Y n L J : ℕ) (A : Finset ℕ) : ℝ :=
  weight n (lowMarks Y n L A) +
    weight n (relaxedBand n L (Nat.sqrt (n-1)) J)

theorem relaxed_middle_error {Y n L F B J : ℕ} {A : Finset ℕ} {b : Bool}
    (g : Greedy b n A) (hl : Y<L) (hf : 1≤F) (hj : 1≤J)
    (hLB : J*B≤L) :
    |weight n (band Y n A) - relaxedMiddleCore Y n L J A| ≤
      middleError n L F B J := by
  rw [strict_split g.1 hl]
  unfold relaxedMiddleCore middleError
  have he : weight n (lowMarks Y n L A) +
      weight n (offsetSlice n L (Nat.sqrt (n-1)) A) -
      (weight n (lowMarks Y n L A) +
        weight n (relaxedBand n L (Nat.sqrt (n-1)) J)) =
      weight n (offsetSlice n L (Nat.sqrt (n-1)) A) -
        weight n (relaxedBand n L (Nat.sqrt (n-1)) J) := by ring
  rw [he]
  exact relaxed_slice_error g (by omega) hf hj hLB

def RelaxedCoreSubsequence (L J : ℕ → ℕ) : Prop :=
  ∃ C : ℝ, ∀ K : ℕ, ∃ Y ≥ K, ∃ A : Finset ℕ,
    Greedy true (prim Y) A ∧ relaxedMiddleCore Y (prim Y) (L Y) (J Y) A ≤ C

/-- Exact same-sequence reduction, conditional only on the arithmetic bill
already isolated in PR #95. The near-rough candidate need not be selected. -/
theorem bounded_iff_relaxed_core (L F B J : ℕ → ℕ) (N : ℕ) (E : ℝ)
    (hc : ∀ Y ≥ N, Y<L Y ∧ 1≤F Y ∧ 1≤J Y ∧ J Y*B Y≤L Y)
    (herr : ∀ Y ≥ N, middleError (prim Y) (L Y) (F Y) (B Y) (J Y) ≤ E) :
    BoundedSubsequence ↔ RelaxedCoreSubsequence L J := by
  constructor
  · rintro ⟨C,h⟩
    refine ⟨C+E,?_⟩
    intro K
    obtain ⟨Y,hy,A,g,hC⟩ := h (max K N)
    have hN := (le_max_right K N).trans hy
    obtain ⟨hl,hf,hj,hLB⟩ := hc Y hN
    have he := (abs_le.mp ((relaxed_middle_error g hl hf hj hLB).trans
      (herr Y hN))).1
    exact ⟨Y,(le_max_left K N).trans hy,A,g,by linarith only [he,hC]⟩
  · rintro ⟨C,h⟩
    refine ⟨C+E,?_⟩
    intro K
    obtain ⟨Y,hy,A,g,hC⟩ := h (max K N)
    have hN := (le_max_right K N).trans hy
    obtain ⟨hl,hf,hj,hLB⟩ := hc Y hN
    have he := (abs_le.mp ((relaxed_middle_error g hl hf hj hLB).trans
      (herr Y hN))).2
    exact ⟨Y,(le_max_left K N).trans hy,A,g,by linarith only [he,hC]⟩

end Erdos460.Middle

#print axioms Erdos460.Middle.cellCode_mem
#print axioms Erdos460.Middle.cellCode_injOn
#print axioms Erdos460.Middle.billCells_sum
#print axioms Erdos460.Middle.entire_window_fringe_budget
#print axioms Erdos460.Middle.relaxed_sdiff_eq
#print axioms Erdos460.Middle.deep_subset_relaxed
#print axioms Erdos460.Middle.relaxed_band_bounds
#print axioms Erdos460.Middle.relaxed_slice_error
#print axioms Erdos460.Middle.relaxed_controls

#print axioms Erdos460.Middle.billCells_image_eq
#print axioms Erdos460.Middle.entire_window_fringe_identity
#print axioms Erdos460.Middle.relaxed_middle_error
#print axioms Erdos460.Middle.bounded_iff_relaxed_core
