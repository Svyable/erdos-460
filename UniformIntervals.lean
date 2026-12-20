import DensityOneUnconditional
import ProblemSpec

/-! Uniform interval version of the periodic-minorant argument of DensityOne.
The shift is chosen after the interval length. All constants are independent
of it. We count low values of the forced rough mass itself. -/

open Finset Filter
namespace Erdos460.UniformIntervals
open DensityOne PeriodVariance

private theorem trunc_le {D n b : ℕ}
    (hDn : D < n) (hb : b+D ≤ n) :
    roughTrunc D n ≤ weight n ((roughSet n).filter fun m => b ≤ m) := by
  classical
  unfold roughTrunc weight
  rw [← Finset.sum_filter]
  set F := (Finset.Icc 1 D).filter fun a ↦ RoughOffset a n
  have hinj : Set.InjOn (fun a ↦ n - a) (F : Set ℕ) := by
    intro x hx y hy hxy
    have hx' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).2
    have hy' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1).2
    simp only at hxy
    omega
  have himg : ∑ a ∈ F, 1 / (a : ℝ) = ∑ m ∈ F.image (fun a ↦ n - a), 1 / ((n - m : ℕ) : ℝ) := by
    rw [Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro a ha
    have ha' := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).2
    congr 2
    omega
  rw [himg]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro m hm
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hm
    have haF := Finset.mem_filter.mp ha
    have ha1 := Finset.mem_Icc.mp haF.1
    refine mem_filter.mpr ⟨?_, by omega⟩
    simp only [roughSet, Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨by omega, by omega⟩, rough_of_roughOffset (by omega) haF.2⟩
  · intro _ _ _
    positivity


private theorem rotate {P : ℕ} {f : ℕ → ℝ} (hp : Function.Periodic f P) (b : ℕ) :
    (∑ i ∈ range P, f (b+i)) = ∑ i ∈ range P, f i := by
  have he : (∑ i ∈ range (b+P), f i) = ∑ i ∈ range (P+b), f i := by
    rw [Nat.add_comm b P]
  rw [sum_range_add, sum_range_add] at he
  have ht : (∑ i ∈ range b, f (P+i)) = ∑ i ∈ range b, f i := by
    apply sum_congr rfl
    intro i _
    simpa only [Nat.add_comm P i] using hp i
  rw [ht] at he
  linarith

private theorem shifted_bound {P : ℕ} {f : ℕ → ℝ} (hP : 0 < P)
    (hp : Function.Periodic f P) (b N : ℕ) {T : ℝ} (hT : T < periodMean f P) :
    (lowCount (fun i => f (b+i)) T N : ℝ) ≤
      N * periodVar f P / (periodMean f P - T)^2 + P := by
  let g := fun i => f (b+i)
  have hg : Function.Periodic g P := fun i => by
    simpa only [g, Nat.add_assoc] using hp (b+i)
  have hm : periodMean g P = periodMean f P := by
    unfold periodMean g
    rw [rotate hp b]
  have hv : periodVar g P = periodVar f P := by
    unfold periodVar
    rw [hm]
    have hh : Function.Periodic (fun i => (f i - periodMean f P)^2) P := by
      intro i
      simp only [hp i]
    exact congrArg (fun x : ℝ => x / P) (rotate hh b)
  have h := lowCount_le_of_periodic hP hg (hm.symm ▸ hT : T < periodMean g P) N
  rw [hm, hv] at h
  exact h

noncomputable def count (T : ℝ) (b N : ℕ) : ℕ :=
  lowCount (fun i => weight (b+i) (roughSet (b+i))) T N

/-- The translate m = b enters at endpoint b+1, so belongs to the new part. -/
noncomputable def fresh (b i : ℕ) : ℝ :=
  weight (b+i) ((roughSet (b+i)).filter fun m => b ≤ m)

noncomputable def freshCount (T : ℝ) (b N : ℕ) : ℕ :=
  lowCount (fresh b) T N

/-- One fixed primorial gives a simultaneous bound on every interval [b,b+N). -/
theorem fresh_bound (D b N : ℕ) (T : ℝ)
    (hT : T < periodMean (roughTrunc D) (primorial D)) :
    (freshCount T b N : ℝ) ≤ (D+1 : ℕ) + (primorial D : ℝ) +
      N * 2 / (periodMean (roughTrunc D) (primorial D) - T)^2 := by
  classical
  have hsub : (range N).filter (fun i => fresh b i ≤ T) ⊆
      range (D+1) ∪ (range N).filter (fun i => roughTrunc D (b+i) ≤ T) := by
    intro i hi
    obtain ⟨hi, hle⟩ := mem_filter.mp hi
    by_cases h : i < D+1
    · exact mem_union.mpr (Or.inl (mem_range.mpr h))
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hi,
        (trunc_le (D := D) (n := b+i) (b := b) (by omega) (by omega)).trans hle⟩))
  have hc : (freshCount T b N : ℝ) ≤ ((D+1 : ℕ) : ℝ) +
      lowCount (fun i => roughTrunc D (b+i)) T N := by
    have := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_range] at this
    exact_mod_cast this
  have hh := shifted_bound (primorial_pos D) (roughTrunc_periodic D) b N hT
  have hv := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (periodVar_roughTrunc_le D) (Nat.cast_nonneg (α := ℝ) N))
    (sq_nonneg (periodMean (roughTrunc D) (primorial D) - T))
  linarith

/-- Even after deleting every translate from before the start, low mass is uniformly rare. -/
theorem fresh_uniform (T ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ N ≥ K, ∀ b : ℕ, (freshCount T b N : ℝ) < N * ε := by
  have hmean := tendsto_periodMean_of_mertens mertensLower_holds
  obtain ⟨D, hD⟩ := (hmean.eventually (eventually_ge_atTop (T + (4/ε + 1)))).exists
  let x := periodMean (roughTrunc D) (primorial D) - T
  change T + (4/ε + 1) ≤ periodMean (roughTrunc D) (primorial D) at hD
  have hx : 4/ε + 1 ≤ x := by unfold x; linarith
  have hx1 : 1 ≤ x := by linarith [show 0 ≤ 4/ε by positivity]
  have hx2 : 4 ≤ x^2 * ε := by
    apply (div_le_iff₀ hε).mp
    nlinarith
  obtain ⟨K,hK⟩ := exists_nat_gt (2 * (((D+1 : ℕ) : ℝ) + primorial D) / ε)
  refine ⟨K, ?_⟩
  intro N hN b
  have hn : (K : ℝ) ≤ N := by exact_mod_cast hN
  have hsmall := (div_lt_iff₀ hε).mp (hK.trans_le hn)
  have hlarge : (N : ℝ) * 2 / x^2 ≤ N * ε / 2 := by
    have hxp : 0 < x := by linarith
    rw [div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hx2 (Nat.cast_nonneg (α := ℝ) N)]
  have ht : T < periodMean (roughTrunc D) (primorial D) := by unfold x at hx1; linarith
  unfold x at hlarge
  linarith [fresh_bound D b N T ht]

/-- The old contribution never exceeds the starting mass, even across a rank drop. -/
theorem sandwich (b i : ℕ) :
    fresh b i ≤ weight (b+i) (roughSet (b+i)) ∧
    weight (b+i) (roughSet (b+i)) ≤ fresh b i + weight b (roughSet b) := by
  classical
  let S := (roughSet (b+i)).filter fun m => b ≤ m
  let O := roughSet (b+i) \ S
  have hs : S ⊆ roughSet (b+i) := filter_subset _ _
  have ho : O ⊆ roughSet b := by
    intro m hm
    obtain ⟨hr, hn⟩ := mem_sdiff.mp hm
    have hl : m < b := lt_of_not_ge fun h => hn (mem_filter.mpr ⟨hr,h⟩)
    obtain ⟨hi, hrough⟩ := mem_filter.mp hr
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨(mem_Ico.mp hi).1, hl⟩, ?_⟩
    rcases hrough with h | h
    · exact Or.inl h
    · exact Or.inr fun p hp hd => lt_of_le_of_lt (by omega) (h p hp hd)
  have hu : weight (b+i) O ≤ weight b (roughSet b) := by
    refine le_trans (b := weight b O) ?_ ?_
    · unfold weight
      apply sum_le_sum
      intro m hm
      have := (mem_Ico.mp (mem_filter.mp (ho hm)).1).2
      apply one_div_le_one_div_of_le
      · exact_mod_cast (show 0 < b-m by omega)
      · exact_mod_cast (show b-m ≤ b+i-m by omega)
    · unfold weight
      exact sum_le_sum_of_subset_of_nonneg ho (fun _ _ _ => by positivity)
  have he : weight (b+i) O + fresh b i = weight (b+i) (roughSet (b+i)) :=
    sum_sdiff hs
  have hn : 0 ≤ weight (b+i) O := by
    unfold weight
    exact sum_nonneg fun _ _ => by positivity
  constructor <;> linarith

theorem count_squeeze (T : ℝ) (b N : ℕ) :
    freshCount (T - weight b (roughSet b)) b N ≤ count T b N ∧
    count T b N ≤ freshCount T b N := by
  classical
  unfold freshCount count lowCount
  constructor
  · apply card_le_card
    intro i hi
    obtain ⟨hm,hl⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hm, (sandwich b i).2.trans (le_sub_iff_add_le.mp hl)⟩
  · apply card_le_card
    intro i hi
    obtain ⟨hm,hl⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hm, (sandwich b i).1.trans hl⟩

/-- One fixed primorial gives a simultaneous bound on every interval [b,b+N). -/
theorem interval_bound (D b N : ℕ) (T : ℝ)
    (hT : T < periodMean (roughTrunc D) (primorial D)) :
    (count T b N : ℝ) ≤ (D+1 : ℕ) + (primorial D : ℝ) +
      N * 2 / (periodMean (roughTrunc D) (primorial D) - T)^2 := by
  exact le_trans (Nat.cast_le.mpr (count_squeeze T b N).2) (fresh_bound D b N T hT)

/-- For any fixed threshold, its exceptional set has upper Banach density zero. -/
theorem uniform_low (T ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ N ≥ K, ∀ b : ℕ, (count T b N : ℝ) < N * ε := by
  obtain ⟨K,hK⟩ := fresh_uniform T ε hε
  exact ⟨K, fun N hN b =>
    lt_of_le_of_lt (Nat.cast_le.mpr (count_squeeze T b N).2) (hK N hN b)⟩

/-- Discard a fixed number of young terms. All remaining translates
were already rough at every endpoint in the preceding window. -/
theorem old_witness (n D : ℕ) (T : ℝ)
    (h : T + D < weight n (roughSet n)) :
    ∃ S : Finset ℕ, T < weight n S ∧
      ∀ t : ℕ, n-D ≤ t → t ≤ n → S ⊆ roughSet t ∧ weight n S ≤ weight t S := by
  classical
  let S := (roughSet n).filter fun m => m < n-D
  have hs : S ⊆ roughSet n := filter_subset _ _
  have hy : roughSet n \ S ⊆ Ico (n-D) n := by
    intro m hm
    obtain ⟨hr,hn⟩ := mem_sdiff.mp hm
    have hmn := (mem_Ico.mp (mem_filter.mp hr).1).2
    exact mem_Ico.mpr ⟨le_of_not_gt (fun hl => hn (mem_filter.mpr ⟨hr,hl⟩)), hmn⟩
  have hcost : weight n (roughSet n \ S) ≤ (D : ℝ) := by
    unfold weight
    calc
      _ ≤ ∑ _m ∈ roughSet n \ S, (1 : ℝ) := by
        apply sum_le_sum
        intro m hm
        have hu := (mem_Ico.mp (hy hm)).2
        have hd : (1 : ℝ) ≤ ((n-m : ℕ) : ℝ) := by
          exact_mod_cast (show 1 ≤ n-m by omega)
        simpa using one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) hd
      _ ≤ D := by
        have hcard := card_le_card hy
        rw [Nat.card_Ico] at hcard
        rw [sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast (show (roughSet n \ S).card ≤ D by omega)
  have he : weight n (roughSet n \ S) + weight n S = weight n (roughSet n) :=
    sum_sdiff hs
  refine ⟨S, by linarith, ?_⟩
  intro t hlo hhi
  constructor
  · intro m hm
    obtain ⟨hr, hm'⟩ := mem_filter.mp hm
    obtain ⟨hi, hrough⟩ := mem_filter.mp hr
    have hl := (mem_Ico.mp hi).1
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨hl, by omega⟩, ?_⟩
    rcases hrough with h1 | h1
    · exact Or.inl h1
    · exact Or.inr fun p hp hpm => lt_of_le_of_lt (by omega) (h1 p hp hpm)
  · unfold weight
    apply sum_le_sum
    intro m hm
    have := (mem_filter.mp hm).2
    apply one_div_le_one_div_of_le
    · exact_mod_cast (show 0 < t-m by omega)
    · exact_mod_cast (show t-m ≤ n-m by omega)

/-- Aside from fewer than εN endpoints in any long interval, each
endpoint has one common set paying more than T across its last D steps. -/
theorem uniform_survival (D : ℕ) (T ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ N ≥ K, ∀ b : ℕ, ∃ E : Finset ℕ,
      (E.card : ℝ) < N * ε ∧
      ∀ i < N, i ∉ E → ∃ S : Finset ℕ, ∀ t : ℕ, b+i-D ≤ t → t ≤ b+i →
        S ⊆ roughSet t ∧ T < weight t S := by
  classical
  obtain ⟨K,hK⟩ := uniform_low (T+D) ε hε
  refine ⟨K, fun N hN b => ⟨(range N).filter
    (fun i => weight (b+i) (roughSet (b+i)) ≤ T+D), hK N hN b, ?_⟩⟩
  intro i hi he
  have h : T+D < weight (b+i) (roughSet (b+i)) :=
    lt_of_not_ge fun hle => he (mem_filter.mpr ⟨mem_range.mpr hi,hle⟩)
  obtain ⟨S,hs,hS⟩ := old_witness (b+i) D T h
  refine ⟨S, fun t hl hu => ?_⟩
  exact ⟨(hS t hl hu).1, hs.trans_le (hS t hl hu).2⟩

/-- A cofinal supply of low starts would give arbitrarily long dense
forward windows. Both the new threshold and the density are fixed before
choosing the window. -/
def Propagation : Prop :=
  ∀ C : ℝ, (∀ B : ℕ, ∃ b ≥ B, weight b (roughSet b) ≤ C) →
    ∃ T ε : ℝ, 0 < ε ∧ ∀ K : ℕ, ∃ b ≥ K, weight b (roughSet b) ≤ C ∧
      ∃ N ≥ K, (N : ℝ) * ε ≤ count T b N

/-- Even this weak propagation principle has the full strength of the target. -/
theorem propagation_iff : Propagation ↔ ProblemSpec.RoughDiverges true := by
  constructor
  · intro hp C
    by_cases h : ∀ B : ℕ, ∃ b ≥ B, weight b (roughSet b) ≤ C
    · obtain ⟨T, ε, hε, hw⟩ := hp C h
      obtain ⟨K,hK⟩ := uniform_low T ε hε
      obtain ⟨b, _, _, N, hN, hd⟩ := hw K
      exact ((not_lt_of_ge hd) (hK N hN b)).elim
    · by_contra hbad
      apply h
      intro B
      by_contra hn
      apply hbad
      refine ⟨B, fun n hnb _ _ => ?_⟩
      exact lt_of_not_ge fun hl => hn ⟨n,hnb,hl⟩
  · intro hd C hc
    obtain ⟨K,hK⟩ := hd C
    obtain ⟨b,hb,hl⟩ := hc K
    obtain ⟨A,hA⟩ := greedy_exists true b
    exact ((not_lt_of_ge hl) (hK b hb A hA)).elim

end Erdos460.UniformIntervals
#print axioms Erdos460.UniformIntervals.interval_bound
#print axioms Erdos460.UniformIntervals.uniform_low
#print axioms Erdos460.UniformIntervals.old_witness
#print axioms Erdos460.UniformIntervals.uniform_survival
#print axioms Erdos460.UniformIntervals.fresh_bound
#print axioms Erdos460.UniformIntervals.fresh_uniform
#print axioms Erdos460.UniformIntervals.sandwich
#print axioms Erdos460.UniformIntervals.count_squeeze
#print axioms Erdos460.UniformIntervals.propagation_iff
