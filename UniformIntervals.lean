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

/-- Fresh translates at b+h which fail the same-age test at b. -/
noncomputable def lost (b h : ℕ) : Finset ℕ := by
  classical
  exact ((roughSet (b+h)).filter fun m => b ≤ m).filter fun m => m-h ∉ roughSet b

/-- Keep only ages already tested by this shift. -/
noncomputable def tested (b h : ℕ) : Finset ℕ :=
  (roughSet b).filter fun x => b-x ≤ h

theorem transport_bound (b h : ℕ) (hh : h < b) :
    fresh b h ≤ weight (b+h) (lost b h) + weight b (tested b h) := by
  classical
  let F := (roughSet (b+h)).filter fun m => b ≤ m
  let S := F \ lost b h
  have hs : lost b h ⊆ F := filter_subset _ _
  have hmem (m : ℕ) (hm : m ∈ S) : b ≤ m ∧ m-h ∈ tested b h := by
    obtain ⟨hf,hl⟩ := mem_sdiff.mp hm
    have hb := (mem_filter.mp hf).2
    have hr : m-h ∈ roughSet b := by
      by_contra hn
      exact hl (mem_filter.mpr ⟨hf,hn⟩)
    exact ⟨hb,mem_filter.mpr ⟨hr,by omega⟩⟩
  have hinj : Set.InjOn (fun m => m-h) (S : Set ℕ) := by
    intro x hx y hy he
    have := (hmem x hx).1
    have := (hmem y hy).1
    simp only at he
    omega
  have hi : S.image (fun m => m-h) ⊆ tested b h := by
    intro x hx
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hx
    exact (hmem m hm).2
  have hw : weight (b+h) S ≤ weight b (tested b h) := by
    refine le_trans (b := weight b (S.image fun m => m-h)) ?_ ?_
    · unfold weight
      rw [sum_image hinj]
      apply sum_le_sum
      intro m hm
      have := (hmem m hm).1
      rw [show b+h-m = b-(m-h) by omega]
    · unfold weight
      exact sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ => by positivity)
  have he : weight (b+h) S + weight (b+h) (lost b h) = fresh b h := sum_sdiff hs
  linarith

/-- Every failed transfer has an actual prime obstruction outside the
shared primorial. In particular all ages up to D transfer. -/
theorem lost_prime {b h D m : ℕ} (hh : h < b) (hd : primorial D ∣ h)
    (hm : m ∈ lost b h) :
    ∃ p : ℕ, p.Prime ∧ D < p ∧ p ≤ b+h-m ∧ p ∣ m-h ∧ ¬ p ∣ h := by
  classical
  obtain ⟨hf,hn⟩ := mem_filter.mp hm
  obtain ⟨hr,hb⟩ := mem_filter.mp hf
  obtain ⟨hi,hrough⟩ := mem_filter.mp hr
  have hu := (mem_Ico.mp hi).2
  have hbad : ¬ ∀ p : ℕ, p.Prime → p ∣ m-h → b-(m-h) < p := by
    intro hp
    exact hn (mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, Or.inr hp⟩)
  obtain ⟨p,hp⟩ := not_forall.mp hbad
  obtain ⟨hp,hp'⟩ := not_imp.mp hp
  obtain ⟨hmh,hle⟩ := not_imp.mp hp'
  have hnd : ¬ p ∣ h := by
    intro hph
    have hpm : p ∣ m := by
      simpa only [Nat.sub_add_cancel (show h ≤ m by omega)] using dvd_add hmh hph
    rcases hrough with he | he
    · exact hp.not_dvd_one (he ▸ hpm)
    · have := he p hp hpm
      omega
  exact ⟨p,hp,lt_of_not_ge (fun h => hnd (dvd_trans
    ((Nat.Prime.dvd_primorial_iff hp).mpr h) hd)),by omega,hmh,hnd⟩

/-- At multiples of the whole testing primorial only age one can return. -/
theorem tested_one {b H h : ℕ} (hH : primorial H ∣ b) (hh : h ≤ H) :
    weight b (tested b h) ≤ 1 := by
  classical
  have hs : tested b h ⊆ {b-1} := by
    intro x hx
    obtain ⟨hr,ha⟩ := mem_filter.mp hx
    obtain ⟨hi,hr⟩ := mem_filter.mp hr
    have hxb := (mem_Ico.mp hi).2
    apply mem_singleton.mpr
    by_contra he
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show b-x ≠ 1 by omega)
    have hle := Nat.le_of_dvd (show 0 < b-x by omega) hd
    have hb := dvd_trans ((Nat.Prime.dvd_primorial_iff hp).mpr (hle.trans (ha.trans hh))) hH
    have hx' : p ∣ x := by
      simpa only [Nat.sub_sub_self hxb.le] using Nat.dvd_sub hb hd
    rcases hr with h | h
    · exact hp.not_dvd_one (h ▸ hx')
    · exact (not_lt_of_ge hle) (h p hp hx')
  unfold weight
  refine le_trans (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)) ?_
  rw [sum_singleton]
  by_cases hb : b = 0
  · simp [hb]
  · rw [show b-(b-1) = 1 by omega]
    norm_num

/-- Regeneration persists on every fixed arithmetic progression of shifts.
The length threshold is independent of the starting endpoint. -/
theorem many_shifts (P : ℕ) (hp : 0 < P) (T ε : ℝ) (he : 0 < ε) :
    ∃ K : ℕ, ∀ N ≥ K, ∀ b : ℕ, ∃ E : Finset ℕ, (E.card : ℝ) < N * ε ∧
      ∀ i < N, i ∉ E → T < fresh b (P*i) := by
  classical
  obtain ⟨K,hK⟩ := fresh_uniform T (ε / P) (by positivity)
  refine ⟨K, ?_⟩
  intro N hN b
  let E := (range N).filter fun i => fresh b (P*i) ≤ T
  refine ⟨E, ?_, ?_⟩
  · have hi : Set.InjOn (fun i => P*i) (E : Set ℕ) := by
      intro i _ j _ hij
      exact Nat.eq_of_mul_eq_mul_left hp hij
    have hs : E.image (fun i => P*i) ⊆
        (range (P*N)).filter (fun j => fresh b j ≤ T) := by
      intro j hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      obtain ⟨hm,hl⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp hm) hp), hl⟩
    have hc := card_le_card hs
    rw [card_image_of_injOn hi] at hc
    have hn := hN.trans (Nat.le_mul_of_pos_left N hp)
    have hl := lt_of_le_of_lt (Nat.cast_le.mpr (show E.card ≤ freshCount T b (P*N) from hc))
      (hK (P*N) hn b)
    refine hl.trans_eq ?_
    have hpr : (P : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
  · intro i hi hn
    exact lt_of_not_ge fun hl => hn (mem_filter.mpr ⟨mem_range.mpr hi,hl⟩)

/-- A truly low endpoint would need large failed mass on almost every
aligned shift, with every obstruction certified by lost_prime. -/
theorem low_obstruction (D : ℕ) (C T ε : ℝ) (he : 0 < ε) :
    ∃ K : ℕ, ∀ N ≥ K, ∀ b > primorial D * N, weight b (roughSet b) ≤ C →
      ∃ E : Finset ℕ, (E.card : ℝ) < N * ε ∧
        ∀ i < N, i ∉ E → T < weight (b + primorial D*i) (lost b (primorial D*i)) := by
  obtain ⟨K,hK⟩ := many_shifts (primorial D) (primorial_pos D) (T+C) ε he
  refine ⟨K, ?_⟩
  intro N hN b hb hc
  obtain ⟨E,hE,hw⟩ := hK N hN b
  refine ⟨E,hE,?_⟩
  intro i hi hn
  have ht : weight b (tested b (primorial D*i)) ≤ weight b (roughSet b) := by
    unfold weight tested
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
  have hh := lt_trans (Nat.mul_lt_mul_of_pos_left hi (primorial_pos D)) hb
  linarith [transport_bound b _ hh, hw i hi hn]

/-- Unconditional counterexamples to same-age transport with any prescribed
shared primorial. The starts have small tested prefixes, with no claim
about their full mass. All ages fit strictly inside the original endpoint. -/
theorem transport_fails (D : ℕ) (T ε : ℝ) (he : 0 < ε) :
    ∃ K : ℕ, ∀ N ≥ K, ∀ B : ℕ, ∃ b ≥ B, primorial D * N < b ∧
      primorial (primorial D * N) ∣ b ∧
      ∃ E : Finset ℕ, (E.card : ℝ) < N * ε ∧
        ∀ i < N, i ∉ E → weight b (tested b (primorial D*i)) ≤ 1 ∧
          T < weight (b + primorial D*i) (lost b (primorial D*i)) := by
  obtain ⟨K,hK⟩ := many_shifts (primorial D) (primorial_pos D) (T+1) ε he
  refine ⟨K, ?_⟩
  intro N hN B
  let H := primorial D * N
  let b := primorial H * (B+H+1)
  have hb : B+H+1 ≤ b := Nat.le_mul_of_pos_left _ (primorial_pos H)
  have hd : primorial H ∣ b := dvd_mul_right _ _
  have hu : H < b := by omega
  obtain ⟨E,hE,hw⟩ := hK N hN b
  refine ⟨b,by omega,hu,hd,E,hE,?_⟩
  intro i hi hn
  have hh : primorial D*i < H := Nat.mul_lt_mul_of_pos_left hi (primorial_pos D)
  have ht := tested_one hd hh.le
  refine ⟨ht,?_⟩
  linarith [transport_bound b _ (hh.trans hu), hw i hi hn]

/-- All primes through H except q divide n. -/
def Missing (q H n : ℕ) : Prop :=
  ¬ q ∣ n ∧ ∀ p : ℕ, p.Prime → p ≤ H → p ≠ q → p ∣ n

theorem missing_exists {q H : ℕ} (hq : q.Prime) (B : ℕ) :
    ∃ n ≥ B, H < n ∧ Missing q H n := by
  let S := (Nat.primesLE H).erase q
  let M := ∏ p ∈ S, p
  have hp (p : ℕ) (h : p ∈ S) := (Nat.mem_primesLE.mp (mem_erase.mp h).2).2
  have hm : 0 < M := prod_pos fun p h => (hp p h).pos
  have hc : q.Coprime M := Nat.Coprime.prod_right fun p h =>
    (Nat.coprime_primes hq (hp p h)).mpr (Ne.symm (mem_erase.mp h).1)
  let L := q * (B+H+1) + 1
  have hl : B+H+1 ≤ q * (B+H+1) := Nat.le_mul_of_pos_left _ hq.pos
  have hml : L ≤ M * L := Nat.le_mul_of_pos_left _ hm
  refine ⟨M*L, by unfold L at hml ⊢; omega, by unfold L at hml ⊢; omega, ?_, ?_⟩
  · intro hd
    rcases hq.dvd_mul.mp hd with h | h
    · exact hq.coprime_iff_not_dvd.mp hc h
    · exact hq.not_dvd_one ((Nat.dvd_add_right (dvd_mul_right q (B+H+1))).mp h)
  · intro p hp' hle hne
    have hx : p ∈ S := mem_erase.mpr ⟨hne, Nat.mem_primesLE.mpr ⟨hle,hp'⟩⟩
    exact dvd_mul_of_dvd_left (dvd_prod_of_mem (fun x : ℕ => x) hx) _

theorem missing_ages {q H n a : ℕ} (hq : q.Prime) (hm : Missing q H n)
    (hn : H < n) (ha : 0 < a) (haH : a ≤ H) :
    n-a ∈ roughSet n ↔ ∃ k : ℕ, a = q^k := by
  classical
  have hsub : n-(n-a) = a := by omega
  constructor
  · intro h
    have hr := (mem_filter.mp h).2
    rw [hsub] at hr
    refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd ha.ne' ?_⟩
    intro p hp hd
    by_contra he
    have hl := Nat.le_of_dvd ha hd
    have hx := Nat.dvd_sub (hm.2 p hp (hl.trans haH) he) hd
    rcases hr with h1 | h1
    · rw [h1] at hx
      exact hp.not_dvd_one hx
    · exact (not_lt_of_ge hl) (h1 p hp hx)
  · rintro ⟨k,hk⟩
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩, Or.inr ?_⟩
    rw [hsub]
    intro p hp hd
    by_contra! hl
    by_cases he : p = q
    · subst p
      have hk0 : k ≠ 0 := by
        intro h
        rw [h,pow_zero] at hk
        have := hq.two_le
        omega
      have hqa : q ∣ a := hk.symm ▸ dvd_pow_self q hk0
      exact hm.1 (by simpa only [Nat.sub_add_cancel (show a ≤ n by omega)] using dvd_add hd hqa)
    · have hpa : p ∣ a := by
        simpa only [hsub] using Nat.dvd_sub (hm.2 p hp (hl.trans haH) he) hd
      rw [hk] at hpa
      exact he ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hpa))

/-- The entire recovery after age one costs at most 1/(q-1). -/
theorem missing_bound {q H n : ℕ} (hq : q.Prime) (hm : Missing q H n) (hn : H < n) :
    weight n (tested n H) ≤ 1 + 1 / ((q : ℝ)-1) := by
  classical
  let S := tested n H
  let f := fun x : ℕ => (n-x).primeFactorsList.length
  have hf (x : ℕ) (hx : x ∈ S) : n-x = q ^ f x := by
    obtain ⟨hr,ha⟩ := mem_filter.mp hx
    have hl := (mem_Ico.mp (mem_filter.mp hr).1).2
    obtain ⟨k,hk⟩ := (missing_ages hq hm hn (show 0 < n-x by omega) ha).mp
      (by rwa [Nat.sub_sub_self hl.le])
    apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
    intro p hp hd
    rw [hk] at hd
    exact (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hd)
  have hi : Set.InjOn f (S : Set ℕ) := by
    intro x hx y hy he
    have hx' := (mem_Ico.mp (mem_filter.mp (mem_filter.mp hx).1).1).2
    have hy' := (mem_Ico.mp (mem_filter.mp (mem_filter.mp hy).1).1).2
    have he' := hf x hx
    rw [he, ← hf y hy] at he'
    omega
  have hs : S.image f ⊆ range H := by
    intro k hk
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hk
    apply mem_range.mpr
    have ht := (mem_filter.mp hx).2
    rw [hf x hx] at ht
    exact lt_of_lt_of_le (Nat.lt_pow_self hq.one_lt) ht
  have he : weight n S = ∑ k ∈ S.image f, ((q : ℝ)⁻¹)^k := by
    unfold weight
    rw [sum_image hi]
    apply sum_congr rfl
    intro x hx
    rw [hf x hx, Nat.cast_pow, one_div, inv_pow]
  rw [show tested n H = S from rfl, he]
  refine le_trans (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)) ?_
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
  have hg := geom_sum_mul ((q : ℝ)⁻¹) H
  have hh : (∑ i ∈ range H, ((q : ℝ)⁻¹)^i) * ((q : ℝ)-1) ≤ q := by
    have hh := congrArg (fun z : ℝ => z * q) hg
    rw [mul_assoc, sub_mul, inv_mul_cancel₀ (by positivity)] at hh
    nlinarith [show 0 ≤ ((q : ℝ)⁻¹)^H * q by positivity]
  rw [← sub_le_iff_le_add', le_div_iff₀ (by linarith : 0 < (q : ℝ)-1)]
  linarith

/-- Exact inverse. The first surviving age after one is precisely
the least prime missing from the endpoint. -/
theorem first_missing_iff {n q : ℕ} (hq : q.Prime) (hn : q < n) :
    Missing q q n ↔ n-q ∈ roughSet n ∧
      ∀ a : ℕ, 1 < a → a < q → n-a ∉ roughSet n := by
  classical
  constructor
  · intro hm
    refine ⟨(missing_ages hq hm hn hq.pos le_rfl).mpr ⟨1,by simp⟩, ?_⟩
    intro a ha hl hr
    obtain ⟨k,hk⟩ := (missing_ages hq hm hn (by omega : 0 < a) hl.le).mp hr
    have hk0 : k ≠ 0 := by
      intro h
      rw [h,pow_zero] at hk
      omega
    have hd : q ∣ a := by rw [hk]; exact dvd_pow_self q hk0
    exact (not_le_of_gt hl) (Nat.le_of_dvd (by omega) hd)
  · rintro ⟨hr,hsmall⟩
    constructor
    · intro hd
      have hx := Nat.dvd_sub hd (dvd_refl q)
      rcases (mem_filter.mp hr).2 with h | h
      · rw [h] at hx
        exact hq.not_dvd_one hx
      · have := h q hq hx
        omega
    · intro p hp hle he
      have hl : p < q := lt_of_le_of_ne hle he
      clear hle he
      revert hp hl
      induction p using Nat.strong_induction_on with
      | ind p ih =>
        intro hp hl
        by_contra hnd
        have hm : Missing p p n := by
          refine ⟨hnd, ?_⟩
          intro r hr hle hne
          have hlt := lt_of_le_of_ne hle hne
          exact ih r hlt hr (hlt.trans hl)
        exact hsmall p hp.one_lt hl ((missing_ages hp hm (hl.trans hn) hp.pos le_rfl).mpr
          ⟨1, by simp⟩)

/-- Uniform compensation on the same progression, with the length
threshold allowed to depend on H. The starting residue is arbitrary
subject to the one missing prime condition. -/
theorem missing_growth {q H : ℕ} (hq : q.Prime) (hH : q ≤ H)
    (T ε : ℝ) (he : 0 < ε) :
    ∃ K : ℕ, ∀ N ≥ K, ∀ b > H, Missing q H b →
      ∃ E : Finset ℕ, (E.card : ℝ) < N * ε ∧
        ∀ i < N, i ∉ E →
          let n := b + primorial H * i
          Missing q H n ∧ T < weight n (roughSet n \ tested n H) := by
  classical
  obtain ⟨K,hK⟩ := many_shifts (primorial H) (primorial_pos H)
    (T + (1 + 1 / ((q : ℝ)-1))) ε he
  refine ⟨K, ?_⟩
  intro N hN b hb hm
  obtain ⟨E,hE,hw⟩ := hK N hN b
  refine ⟨E,hE,?_⟩
  intro i hi hn
  let n := b + primorial H * i
  have hd (p : ℕ) (hp : p.Prime) (hl : p ≤ H) : p ∣ primorial H * i :=
    dvd_mul_of_dvd_left ((Nat.Prime.dvd_primorial_iff hp).mpr hl) _
  have hm' : Missing q H n := by
    refine ⟨fun hh => hm.1 ((Nat.dvd_add_left (hd q hq hH)).mp hh), ?_⟩
    exact fun p hp hl hne => dvd_add (hm.2 p hp hl hne) (hd p hp hl)
  refine ⟨hm',?_⟩
  have hu := missing_bound hq hm' (show H < n by unfold n; omega)
  have hs : tested n H ⊆ roughSet n := filter_subset _ _
  have hx : weight n (roughSet n \ tested n H) + weight n (tested n H) =
      weight n (roughSet n) := sum_sdiff hs
  have ht : T + (1 + 1 / ((q : ℝ)-1)) < weight n (roughSet n) :=
    (hw i hi hn).trans_le (sandwich b _).1
  change T < weight n (roughSet n \ tested n H)
  linarith

/-- Harmonic mass of the positive integers through X. -/
noncomputable def harmonicTo (X : ℕ) : ℝ := ∑ d ∈ Ioc 0 X, 1 / (d : ℝ)

private theorem harmonic_mono {X Y : ℕ} (h : X ≤ Y) : harmonicTo X ≤ harmonicTo Y := by
  unfold harmonicTo
  apply sum_le_sum_of_subset_of_nonneg
  · intro d hd
    exact mem_Ioc.mpr ⟨(mem_Ioc.mp hd).1, (mem_Ioc.mp hd).2.trans h⟩
  · intro _ _ _
    positivity

private theorem harmonic_mul (X Y : ℕ) (hx : 0 < X) :
    harmonicTo (X*Y) ≤ harmonicTo X + harmonicTo Y := by
  suffices ∀ k : ℕ, harmonicTo (X*(k+1)) ≤ harmonicTo X + harmonicTo k from
    (harmonic_mono (Nat.mul_le_mul_left X (Nat.le_succ Y))).trans (this Y)
  intro k
  induction k with
  | zero => simp [harmonicTo]
  | succ k ih =>
    let L := X*(k+1)
    have hl : 0 < L := by unfold L; positivity
    have he : Ioc 0 (L+X) = Ioc 0 L ∪ Ioc L (L+X) := by
      ext j
      simp only [mem_Ioc,mem_union]
      omega
    have hd : Disjoint (Ioc 0 L) (Ioc L (L+X)) := by
      rw [Finset.disjoint_left]
      intro j hj hj'
      exact (not_lt_of_ge (mem_Ioc.mp hj).2) (mem_Ioc.mp hj').1
    have hb : (∑ j ∈ Ioc L (L+X), 1 / (j : ℝ)) ≤ 1 / ((k+1 : ℕ) : ℝ) := by
      calc
        _ ≤ ∑ _j ∈ Ioc L (L+X), 1 / (L : ℝ) := by
          apply sum_le_sum
          intro j hj
          apply one_div_le_one_div_of_le
          · exact_mod_cast hl
          · exact_mod_cast (mem_Ioc.mp hj).1.le
        _ = _ := by
          rw [sum_const, Nat.card_Ioc, Nat.add_sub_cancel_left, nsmul_eq_mul]
          unfold L
          rw [Nat.cast_mul]
          have hx' : (X : ℝ) ≠ 0 := by positivity
          field_simp
    rw [Nat.mul_succ X (k+1)]
    change harmonicTo (L+X) ≤ harmonicTo X + harmonicTo (k+1)
    unfold harmonicTo
    rw [he, sum_union hd, sum_Ioc_succ_top (Nat.zero_le k)]
    exact (add_le_add ih hb).trans_eq (add_assoc _ _ _)

private theorem harmonic_pow (H k : ℕ) (hh : 0 < H) :
    harmonicTo (H^(k+1)) ≤ ((k : ℝ)+1) * harmonicTo H := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ H (k+1), Nat.cast_succ]
    exact (harmonic_mul _ H (by positivity)).trans (by linarith)

/-- A multiplier may use arbitrary powers of primes paid for by n. -/
def Supported (n : ℕ) (D : Finset ℕ) : Prop :=
  ∀ d ∈ D, ∀ p : ℕ, p.Prime → p ∣ d → p ∣ n

private theorem age_coprime {n m d : ℕ} (hm : m ∈ roughSet n)
    (hs : ∀ p : ℕ, p.Prime → p ∣ d → p ∣ n) : (n-m).Coprime d := by
  classical
  obtain ⟨hi,hr⟩ := mem_filter.mp hm
  have hl := (mem_Ico.mp hi).2
  change Nat.gcd (n-m) d = 1
  by_contra h
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h
  have ha := dvd_trans hd (Nat.gcd_dvd_left _ _)
  have hn := hs p hp (dvd_trans hd (Nat.gcd_dvd_right _ _))
  have hpm : p ∣ m := by simpa only [Nat.sub_sub_self hl.le] using Nat.dvd_sub hn ha
  rcases hr with he | he
  · rw [he] at hpm
    exact hp.not_dvd_one hpm
  · exact (not_lt_of_ge (Nat.le_of_dvd (by omega) ha)) (he p hp hpm)

/-- The products of surviving ages and supported multipliers have no collisions. -/
theorem harmonic_packing {n H X : ℕ} {D : Finset ℕ}
    (hd : D ⊆ Ioc 0 H) (hs : Supported n D) :
    weight n (tested n X) * (∑ d ∈ D, 1 / (d : ℝ)) ≤ harmonicTo (X*H) := by
  classical
  let S := tested n X
  let f := fun z : ℕ × ℕ => (n-z.1)*z.2
  have hm {m : ℕ} (h : m ∈ S) : m < n :=
    (mem_Ico.mp (mem_filter.mp (mem_filter.mp h).1).1).2
  have hi : Set.InjOn f (↑(S ×ˢ D) : Set (ℕ × ℕ)) := by
    rintro ⟨m,d⟩ hx ⟨l,e⟩ hy he
    obtain ⟨h1,h2⟩ := mem_product.mp hx
    obtain ⟨h3,h4⟩ := mem_product.mp hy
    change (n-m)*d = (n-l)*e at he
    have ha : n-m ∣ n-l := by
      apply (age_coprime (mem_filter.mp h1).1 (hs e h4)).dvd_of_dvd_mul_right
      rw [← he]
      exact dvd_mul_right _ _
    have hb : n-l ∣ n-m := by
      apply (age_coprime (mem_filter.mp h3).1 (hs d h2)).dvd_of_dvd_mul_right
      rw [he]
      exact dvd_mul_right _ _
    have hab := Nat.dvd_antisymm ha hb
    have hmn : m < n := hm h1
    have hln : l < n := hm h3
    have hml : m = l := by omega
    rw [hab] at he
    exact Prod.ext hml (Nat.eq_of_mul_eq_mul_left (by omega : 0 < n-l) he)
  have hsub : (S ×ˢ D).image f ⊆ Ioc 0 (X*H) := by
    intro z hz
    obtain ⟨⟨m,d⟩,h,rfl⟩ := mem_image.mp hz
    obtain ⟨h1,h2⟩ := mem_product.mp h
    have hmn : m < n := hm h1
    exact mem_Ioc.mpr ⟨Nat.mul_pos (show 0 < n-m by omega) (mem_Ioc.mp (hd h2)).1,
      Nat.mul_le_mul (mem_filter.mp h1).2 (mem_Ioc.mp (hd h2)).2⟩
  unfold harmonicTo
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
  rw [sum_image hi, sum_product]
  unfold weight
  rw [sum_mul_sum]
  apply le_of_eq
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro d _
  change 1 / ((n-m : ℕ) : ℝ) * (1 / (d : ℝ)) = 1 / (((n-m)*d : ℕ) : ℝ)
  rw [Nat.cast_mul, div_mul_div_comm, one_mul]

private theorem harmonic_pos {H : ℕ} (hh : 0 < H) : 0 < harmonicTo H := by
  have h : harmonicTo 1 = 1 := by
    have he : Ioc 0 1 = ({1} : Finset ℕ) := by
      ext i
      simp only [mem_Ioc, mem_singleton]
      omega
    simp [harmonicTo,he]
  exact lt_of_lt_of_le (by rw [h]; norm_num) (harmonic_mono (show 1 ≤ H from hh))

/-- This applies even if H is chosen after n, e.g. just before
its first missing prime. No fixed-cutoff or averaging hypothesis. -/
theorem primorial_power_bound {n H : ℕ} (hh : 0 < H) (hd : primorial H ∣ n) (k : ℕ) :
    weight n (tested n (H^k)) ≤ (k : ℝ)+1 := by
  have hs : Supported n (Ioc 0 H) := by
    intro d h p hp hpd
    obtain ⟨hl,hu⟩ := mem_Ioc.mp h
    exact dvd_trans ((Nat.Prime.dvd_primorial_iff hp).mpr
      ((Nat.le_of_dvd hl hpd).trans hu)) hd
  apply le_of_mul_le_mul_right _ (harmonic_pos hh)
  have ht := harmonic_packing (X := H^k) (Subset.rfl : Ioc 0 H ⊆ Ioc 0 H) hs
  rw [← pow_succ] at ht
  exact ht.trans (harmonic_pow H k hh)

/-- Removing even one prime from the primorial still allows us to
use at least half the multiplier mass. -/
theorem missing_power_bound {n H q : ℕ} (hh : 0 < H) (hq : q.Prime)
    (hm : Missing q H n) (k : ℕ) :
    weight n (tested n (H^k)) ≤ 2 * ((k : ℝ)+1) := by
  classical
  let D := (Ioc 0 H).filter fun d => ¬ q ∣ d
  have hd : D ⊆ Ioc 0 H := filter_subset _ _
  have hs : Supported n D := by
    intro d h p hp hpd
    obtain ⟨hl,hu⟩ := mem_Ioc.mp (hd h)
    exact hm.2 p hp ((Nat.le_of_dvd hl hpd).trans hu)
      (fun he => (mem_filter.mp h).2 (he ▸ hpd))
  have hsub : Ioc 0 H \ D ⊆ (Ioc 0 H).image (fun j => q*j) := by
    intro d h
    obtain ⟨hi,hn⟩ := mem_sdiff.mp h
    have hqd : q ∣ d := by
      by_contra he
      exact hn (mem_filter.mpr ⟨hi,he⟩)
    obtain ⟨j,rfl⟩ := hqd
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
    have hj : 0 < j := by
      by_contra! hz
      rw [show j = 0 by omega, mul_zero] at hl
      omega
    exact mem_image.mpr ⟨j,mem_Ioc.mpr ⟨hj,(Nat.le_mul_of_pos_left j hq.pos).trans hu⟩,rfl⟩
  have hb : (∑ d ∈ Ioc 0 H \ D, 1 / (d : ℝ)) ≤ (1/2 : ℝ)*harmonicTo H := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)) ?_
    have hi : Set.InjOn (fun j => q*j) (↑(Ioc 0 H) : Set ℕ) :=
      fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hq.pos he
    unfold harmonicTo
    rw [sum_image hi, mul_sum]
    apply sum_le_sum
    intro j hj
    rw [Nat.cast_mul, div_mul_div_comm, one_mul]
    apply one_div_le_one_div_of_le
    · have := (mem_Ioc.mp hj).1
      positivity
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hq.two_le) (by positivity)
  have he : (∑ d ∈ Ioc 0 H \ D, 1 / (d : ℝ)) + (∑ d ∈ D, 1 / (d : ℝ)) =
      harmonicTo H := sum_sdiff hd
  have hl : harmonicTo H ≤ 2 * (∑ d ∈ D, 1 / (d : ℝ)) := by linarith
  have hw : 0 ≤ weight n (tested n (H^k)) := by
    unfold weight
    exact sum_nonneg fun _ _ => by positivity
  have ht := harmonic_packing (X := H^k) hd hs
  rw [← pow_succ] at ht
  apply le_of_mul_le_mul_right _ (harmonic_pos hh)
  linarith [mul_le_mul_of_nonneg_left hl hw, ht.trans (harmonic_pow H k hh)]

/-- Exact reduction. For every fixed exponent we can discard the
entire polynomial prefix at every affordable primorial cutoff. -/
theorem power_tail_iff (k : ℕ) :
    ProblemSpec.RoughDiverges true ↔
      ∀ C : ℝ, ∃ B : ℕ, ∀ n ≥ B, ∀ H : ℕ, 0 < H → primorial H ∣ n →
        C < weight n (roughSet n \ tested n (H^k)) := by
  constructor
  · intro h C
    obtain ⟨B,hB⟩ := h (C + ((k : ℝ)+1))
    refine ⟨B, ?_⟩
    intro n hn H hh hd
    obtain ⟨A,hA⟩ := greedy_exists true n
    have ht : C + ((k : ℝ)+1) < weight n (roughSet n) := hB n hn A hA
    have hs : tested n (H^k) ⊆ roughSet n := filter_subset _ _
    have he : weight n (roughSet n \ tested n (H^k)) + weight n (tested n (H^k)) =
        weight n (roughSet n) := sum_sdiff hs
    linarith [primorial_power_bound hh hd k]
  · intro h C
    obtain ⟨B,hB⟩ := h C
    refine ⟨B, ?_⟩
    intro n hn _ _
    have hp : primorial 1 ∣ n := by
      have he : Nat.primesLE 1 = ∅ := by
        ext p
        simp only [Nat.mem_primesLE, notMem_empty, iff_false]
        rintro ⟨hl,hp⟩
        have := hp.two_le
        omega
      rw [primorial_eq_prod,he,prod_empty]
      exact one_dvd _
    refine lt_of_lt_of_le (hB n hn 1 Nat.one_pos hp) ?_
    change weight n (roughSet n \ tested n (1^k)) ≤ weight n (roughSet n)
    unfold weight
    exact sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => by positivity)

open Classical in
/-- Periodic extension of the harmonic mass on the half-open age band (x,D]. -/
noncomputable def window (x D n : ℕ) : ℝ :=
  ∑ a ∈ Ioc x D, if RoughOffset a n then 1 / (a : ℝ) else 0

private theorem window_periodic (x D : ℕ) :
    Function.Periodic (window x D) (primorial D) := by
  classical
  intro n
  unfold window
  apply sum_congr rfl
  intro a ha
  exact if_congr (roughOffset_add_primorial (mem_Ioc.mp ha).2) rfl rfl

private theorem window_mean (x D : ℕ) :
    periodMean (window x D) (primorial D) =
      ∑ a ∈ Ioc x D, ((Nat.totient (primorial a) : ℝ) / primorial a) / a := by
  classical
  unfold periodMean window
  rw [Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a ha
  have haD := (mem_Ioc.mp ha).2
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_roughOffset haD]
  obtain ⟨k, hk⟩ := primorial_dvd_primorial haD
  have hk' : primorial D / primorial a = k := by
    rw [hk, Nat.mul_div_cancel_left _ (primorial_pos a)]
  rw [hk', hk]
  have hPa : (primorial a : ℝ) ≠ 0 := by exact_mod_cast primorial_ne_zero a
  have hk0 : (k : ℝ) ≠ 0 := by
    have : 0 < primorial a * k := hk ▸ primorial_pos D
    exact_mod_cast (Nat.pos_of_mul_pos_left this).ne'
  push_cast
  field_simp

private theorem diag_tail {x D : ℕ} (hx : 0 < x) (hd : x ≤ D) :
    (∑ a ∈ Ioc x D, ((a : ℝ)^2)⁻¹) + 1 / (D : ℝ) ≤ 1 / (x : ℝ) := by
  induction D, hd using Nat.le_induction with
  | base => simp
  | succ d h ih =>
    rw [sum_Ioc_succ_top h, Nat.cast_succ]
    have hd' : (0 : ℝ) < d := by exact_mod_cast (hx.trans_le h)
    have hstep : (((d : ℝ)+1)^2)⁻¹ + 1 / ((d : ℝ)+1) ≤ 1 / (d : ℝ) := by
      field_simp
      nlinarith
    linarith

/-- The later covariance row of every retained age is unchanged.
This gives a decaying bound independent of the upper endpoint. -/
theorem window_variance {x D : ℕ} (hx : 0 < x) (hd : x ≤ D) :
    periodVar (window x D) (primorial D) ≤ 1 / (x : ℝ) := by
  classical
  have he : window x D = fun r => ∑ a ∈ Ioc x D, ind a r / a := by
    funext r
    unfold window ind
    refine sum_congr rfl fun a _ => ?_
    have := roughOffset_iff_roughAt a r
    split_ifs with h1 h2 h2 <;> simp_all
  rw [he, periodVar_sum_eq (primorial_pos D)]
  rw [sum_sum_symm _ _ (fun a b => by
    have := Cv_symm D a b; unfold Cv at this; exact this)]
  have hdiag : ∑ a ∈ Ioc x D, Cv D a a ≤ 1 / (x : ℝ) := by
    refine le_trans (sum_le_sum fun a _ => Cv_diag_le D a) ?_
    linarith [diag_tail hx hd, show (0 : ℝ) ≤ 1 / (D : ℝ) by positivity]
  have hrow : ∑ a ∈ Ioc x D, ∑ b ∈ Ioc x D with a < b, Cv D a b ≤ 0 := by
    apply sum_nonpos
    intro a ha
    obtain ⟨hl,hu⟩ := mem_Ioc.mp ha
    have hs : (Ioc x D).filter (a < ·) = (Icc 1 D).filter (a < ·) := by
      ext b
      simp only [mem_filter,mem_Ioc,mem_Icc]
      omega
    rw [hs]
    exact row_nonpos (by omega) hu
  unfold Cv at hdiag hrow
  linarith

private theorem log_window {x D : ℕ} (hd : x ≤ D) :
    Real.log ((D : ℝ)+1) - Real.log ((x : ℝ)+1) ≤ ∑ a ∈ Ioc x D, 1 / (a : ℝ) := by
  induction D, hd using Nat.le_induction with
  | base => simp
  | succ d h ih =>
    rw [sum_Ioc_succ_top h, Nat.cast_succ]
    let y := (d : ℝ)+1
    have hy : 0 < y := by unfold y; positivity
    have hl := Real.log_le_sub_one_of_pos (show 0 < (y+1)/y by positivity)
    rw [Real.log_div (by positivity) hy.ne', show (y+1)/y - 1 = 1/y by field_simp; ring] at hl
    unfold y at hl
    linarith

/-- One absolute positive threshold for every cubic band. -/
theorem cubic_mean : ∃ c : ℝ, 0 < c ∧ ∀ x : ℕ, 2 ≤ x →
    2*c ≤ periodMean (window x (x^3)) (primorial (x^3)) := by
  obtain ⟨δ,hδ,hM⟩ := mertensLower_holds
  refine ⟨δ/6,by positivity,?_⟩
  intro x hx
  have hx' : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hp : 0 < Real.log x := Real.log_pos (by linarith)
  have hd : x ≤ x^3 := by nlinarith [Nat.mul_le_mul_left x (show 1 ≤ x^2 by nlinarith)]
  have ha : Real.log x ≤ ∑ a ∈ Ioc x (x^3), 1 / (a : ℝ) := by
    have hh := log_window hd
    rw [Nat.cast_pow] at hh
    have he : (x : ℝ) * (x+1) ≤ (x : ℝ)^3 + 1 := by
      nlinarith [mul_nonneg (show 0 ≤ (x : ℝ)-2 by linarith) (sq_nonneg (x : ℝ))]
    have hl := Real.log_le_log (by positivity) he
    rw [Real.log_mul (by positivity) (by positivity)] at hl
    linarith
  rw [window_mean]
  calc
    _ = δ / (3 * Real.log x) * Real.log x := by field_simp; ring
    _ ≤ δ / (3 * Real.log x) * (∑ a ∈ Ioc x (x^3), 1 / (a : ℝ)) :=
      mul_le_mul_of_nonneg_left ha (by positivity)
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro a h
      obtain ⟨hl,hu⟩ := mem_Ioc.mp h
      have hp' : 0 < Real.log a := Real.log_pos (by exact_mod_cast (show 1 < a by omega))
      have hlog := Real.log_le_log (show 0 < (a : ℝ) by exact_mod_cast (show 0 < a by omega))
        (show (a : ℝ) ≤ (x : ℝ)^3 by exact_mod_cast hu)
      rw [Real.log_pow, Nat.cast_ofNat] at hlog
      rw [one_div, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right
        ((div_le_div_of_nonneg_left hδ.le hp' hlog).trans (hM a (by omega))) (by positivity)

/-- The exceptional fraction is at most 1/(x c²) plus the incomplete
period cost. The shift b is unrestricted. -/
theorem cubic_recovery : ∃ c : ℝ, 0 < c ∧ ∀ x : ℕ, 2 ≤ x → ∀ b N : ℕ,
    (lowCount (fun i => window x (x^3) (b+i)) c N : ℝ) ≤
      N * (1 / (x : ℝ)) / c^2 + (primorial (x^3) : ℝ) := by
  obtain ⟨c,hc,hm⟩ := cubic_mean
  refine ⟨c,hc,?_⟩
  intro x hx b N
  have hd : x ≤ x^3 := by nlinarith [Nat.mul_le_mul_left x (show 1 ≤ x^2 by nlinarith)]
  have h := hm x hx
  have ht : c < periodMean (window x (x^3)) (primorial (x^3)) := by linarith
  refine (shifted_bound (primorial_pos _) (window_periodic x (x^3)) b N ht).trans ?_
  refine add_le_add ?_ le_rfl
  have hv := window_variance (by omega : 0 < x) hd
  have hs : c^2 ≤ (periodMean (window x (x^3)) (primorial (x^3)) - c)^2 :=
    pow_le_pow_left₀ hc.le (by linarith) 2
  exact (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α := ℝ) N)) (sq_nonneg _)).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hs)

/-- Count only separated good bands at one endpoint. Touching at the
cut is permitted because the left boundary is open. -/
def Pays (n : ℕ) (c : ℝ) (S : Finset ℕ) : Prop :=
  (∀ x ∈ S, x^3 < n ∧ c ≤ window x (x^3) n) ∧
    (S : Set ℕ).Pairwise (fun x y => Disjoint (Ioc x (x^3)) (Ioc y (y^3)))

theorem paid_mass {n : ℕ} {c : ℝ} {S : Finset ℕ} (hn : 0 < n) (h : Pays n c S) :
    (S.card : ℝ)*c ≤ weight n (roughSet n) := by
  classical
  let f := fun a : ℕ => if RoughOffset a n then 1 / (a : ℝ) else 0
  have hs : S.biUnion (fun x => Ioc x (x^3)) ⊆ Icc 1 (n-1) := by
    intro a ha
    obtain ⟨x,hx,ha⟩ := mem_biUnion.mp ha
    obtain ⟨hl,hu⟩ := mem_Ioc.mp ha
    have := (h.1 x hx).1
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have ht := trunc_le (D := n-1) (n := n) (b := 0) (by omega) (by omega)
  have hf : ((roughSet n).filter fun m => 0 ≤ m) = roughSet n := by simp
  rw [hf] at ht
  calc
    _ = ∑ _x ∈ S, c := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ x ∈ S, ∑ a ∈ Ioc x (x^3), f a := sum_le_sum fun x hx => (h.1 x hx).2
    _ = ∑ a ∈ S.biUnion (fun x => Ioc x (x^3)), f a := (sum_biUnion h.2).symm
    _ ≤ roughTrunc (n-1) n := by
      change _ ≤ ∑ a ∈ Icc 1 (n-1), f a
      apply sum_le_sum_of_subset_of_nonneg hs
      intro a _ _
      unfold f
      split <;> positivity
    _ ≤ _ := ht

theorem rough_of_many_paid (c : ℝ) (hc : 0 < c)
    (h : ∀ k : ℕ, ∃ B : ℕ, ∀ n ≥ B, ∃ S : Finset ℕ, k ≤ S.card ∧ Pays n c S) :
    ProblemSpec.RoughDiverges true := by
  intro C
  obtain ⟨k,hk⟩ := exists_nat_gt (C / c)
  obtain ⟨B,hB⟩ := h k
  refine ⟨B+1,?_⟩
  intro n hn _ _
  obtain ⟨S,hs,hp⟩ := hB n (by omega)
  exact ((div_lt_iff₀ hc).mp hk).trans_le
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) hc.le).trans (paid_mass (by omega) hp))

/-- Simultaneous recovery at one endpoint outside a single exceptional set.
All thresholds are independent of the chosen family and shift. -/
theorem simultaneous_cubic : ∃ c : ℝ, 0 < c ∧ ∀ (S : Finset ℕ) (b N : ℕ),
    (∀ x ∈ S, 2 ≤ x ∧ x^3 < b) →
    (S : Set ℕ).Pairwise (fun x y => Disjoint (Ioc x (x^3)) (Ioc y (y^3))) →
    ∃ E : Finset ℕ,
      (E.card : ℝ) ≤ ∑ x ∈ S, ((N : ℝ) * (1 / (x : ℝ)) / c^2 + (primorial (x^3) : ℝ)) ∧
      ∀ i < N, i ∉ E → Pays (b+i) c S := by
  classical
  obtain ⟨c,hc,h⟩ := cubic_recovery
  refine ⟨c,hc,?_⟩
  intro S b N hs hd
  let bad := fun x : ℕ => (range N).filter fun i => window x (x^3) (b+i) ≤ c
  refine ⟨S.biUnion bad, ?_, ?_⟩
  · have hu : (S.biUnion bad).card ≤ ∑ x ∈ S, (bad x).card := card_biUnion_le
    refine le_trans (Nat.cast_le.mpr hu) ?_
    rw [Nat.cast_sum]
    apply sum_le_sum
    intro x hx
    exact h x (hs x hx).1 b N
  · intro i hi hn
    refine ⟨?_,hd⟩
    intro x hx
    refine ⟨(hs x hx).2.trans_le (Nat.le_add_right _ _), ?_⟩
    exact le_of_not_gt fun hl => hn (mem_biUnion.mpr
      ⟨x,hx,mem_filter.mpr ⟨mem_range.mpr hi,hl.le⟩⟩)

/-- Move the age back with the endpoint. A surviving translate keeps
its integer value and its reciprocal weight can only increase. -/
theorem window_back (n x D h : ℕ) :
    window (x+h) D (n+h) ≤ window x D n := by
  classical
  let f := fun a : ℕ => if RoughOffset a n then 1 / (a : ℝ) else 0
  let S := Ioc (x+h) D
  have hi : Set.InjOn (fun a => a-h) (S : Set ℕ) := by
    intro a ha b hb he
    have ha' := (mem_Ioc.mp ha).1
    have hb' := (mem_Ioc.mp hb).1
    simp only at he
    omega
  have hs : S.image (fun a => a-h) ⊆ Ioc x D := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    obtain ⟨hl,hu⟩ := mem_Ioc.mp ha
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  refine le_trans (b := ∑ a ∈ S.image (fun a => a-h), f a) ?_ ?_
  · rw [sum_image hi]
    unfold window
    apply sum_le_sum
    intro a ha
    have hl := (mem_Ioc.mp ha).1
    unfold f
    by_cases hr : RoughOffset a (n+h)
    · have ht : RoughOffset (a-h) n := by
        intro p hp hle hd
        apply hr p hp (by omega)
        rw [show ((n+h : ℕ) : ℤ) - a = (n : ℤ) - ((a-h : ℕ) : ℤ) by omega]
        exact hd
      rw [ite_eq_left hr,ite_eq_left ht]
      apply one_div_le_one_div_of_le
      · exact_mod_cast (show 0 < a-h by omega)
      · exact_mod_cast Nat.sub_le a h
    · rw [ite_eq_right hr]
      split <;> positivity
  · change _ ≤ ∑ a ∈ Ioc x D, f a
    apply sum_le_sum_of_subset_of_nonneg hs
    intro a _ _
    unfold f
    split <;> positivity

/-- Each scale can choose its own future endpoint. Disjointness is
checked on the receiving bands, so the sum cannot count a witness twice. -/
theorem staggered_mass {n : ℕ} (hn : 0 < n) (S : Finset ℕ) (D h : ℕ → ℕ)
    (hb : ∀ x ∈ S, D x < n)
    (hd : (S : Set ℕ).Pairwise (fun x y => Disjoint (Ioc x (D x)) (Ioc y (D y)))) :
    (∑ x ∈ S, window (x+h x) (D x) (n+h x)) ≤ weight n (roughSet n) := by
  classical
  let f := fun a : ℕ => if RoughOffset a n then 1 / (a : ℝ) else 0
  have hs : S.biUnion (fun x => Ioc x (D x)) ⊆ Icc 1 (n-1) := by
    intro a ha
    obtain ⟨x,hx,ha⟩ := mem_biUnion.mp ha
    obtain ⟨hl,hu⟩ := mem_Ioc.mp ha
    have := hu.trans_lt (hb x hx)
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have ht := trunc_le (D := n-1) (n := n) (b := 0) (by omega) (by omega)
  have hf : ((roughSet n).filter fun m => 0 ≤ m) = roughSet n := by simp
  rw [hf] at ht
  calc
    _ ≤ ∑ x ∈ S, ∑ a ∈ Ioc x (D x), f a := sum_le_sum fun x _ => window_back n x (D x) (h x)
    _ = ∑ a ∈ S.biUnion (fun x => Ioc x (D x)), f a := (sum_biUnion hd).symm
    _ ≤ roughTrunc (n-1) n := by
      change _ ≤ ∑ a ∈ Icc 1 (n-1), f a
      apply sum_le_sum_of_subset_of_nonneg hs
      intro a _ _
      unfold f
      split <;> positivity
    _ ≤ _ := ht

/-- A future witness need only occur once per scale, at any shift up to x. -/
theorem rough_of_staggered (c : ℝ) (hc : 0 < c)
    (h : ∀ k : ℕ, ∃ B : ℕ, ∀ n ≥ B, ∃ S : Finset ℕ, k ≤ S.card ∧
      (∀ x ∈ S, (2*x)^3 < n ∧ ∃ j ≤ x, c ≤ window (2*x) ((2*x)^3) (n+j)) ∧
      (S : Set ℕ).Pairwise (fun x y => Disjoint (Ioc x ((2*x)^3)) (Ioc y ((2*y)^3)))) :
    ProblemSpec.RoughDiverges true := by
  classical
  intro C
  obtain ⟨k,hk⟩ := exists_nat_gt (C / c)
  obtain ⟨B,hB⟩ := h k
  refine ⟨B+1,?_⟩
  intro n hn _ _
  obtain ⟨S,hs,hw,hd⟩ := hB n (by omega)
  have hj : ∀ x : ℕ, ∃ j : ℕ, x ∈ S → c ≤ window (x+j) ((2*x)^3) (n+j) := by
    intro x
    by_cases hx : x ∈ S
    · obtain ⟨j,hj,hp⟩ := (hw x hx).2
      refine ⟨j,fun _ => hp.trans ?_⟩
      unfold window
      apply sum_le_sum_of_subset_of_nonneg
      · intro a ha
        obtain ⟨hl,hu⟩ := mem_Ioc.mp ha
        exact mem_Ioc.mpr ⟨by omega,hu⟩
      · intro a _ _
        split <;> positivity
    · exact ⟨0,fun h' => (hx h').elim⟩
  choose j hj using hj
  have ht := staggered_mass (show 0 < n by omega) S (fun x => (2*x)^3) j
    (fun x hx => (hw x hx).1) hd
  refine lt_of_lt_of_le ((div_lt_iff₀ hc).mp hk) ?_
  refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) hc.le) ?_
  rw [show (S.card : ℝ) * c = ∑ _x ∈ S, c by rw [sum_const,nsmul_eq_mul]]
  exact (sum_le_sum fun x hx => hj x hx).trans ht

/-- A complete dead interval immediately after every primorial multiple.
No uniform positive local mean is possible on this unrestricted scale. -/
theorem dead_interval {b x D i : ℕ} (hb : primorial D ∣ b) (hi : i < x) :
    window x D (b+i) = 0 := by
  classical
  unfold window
  apply sum_eq_zero
  intro a ha
  obtain ⟨hl,hu⟩ := mem_Ioc.mp ha
  apply ite_eq_right
  intro hr
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show a-i ≠ 1 by omega)
  have hle := Nat.le_of_dvd (show 0 < a-i by omega) hd
  have hpb : p ∣ b := dvd_trans ((Nat.Prime.dvd_primorial_iff hp).mpr (by omega)) hb
  apply hr p hp (by omega)
  rw [show ((b+i : ℕ) : ℤ) - a = (b : ℤ) - ((a-i : ℕ) : ℤ) by omega]
  exact dvd_sub (Int.natCast_dvd_natCast.mpr hpb) (Int.natCast_dvd_natCast.mpr hd)

/-- Uniform recovery throughout each scale's own forward interval.
Only the terminal endpoint of each interval is charged. -/
theorem simultaneous_intervals : ∃ c : ℝ, 0 < c ∧ ∀ (S : Finset ℕ) (b N : ℕ),
    (∀ x ∈ S, 1 ≤ x ∧ (2*x)^3 < b) →
    ∃ E : Finset ℕ,
      (E.card : ℝ) ≤ ∑ x ∈ S, ((N : ℝ) * (1 / ((2*x : ℕ) : ℝ)) / c^2 +
        (primorial ((2*x)^3) : ℝ)) ∧
      ∀ i < N, i ∉ E → ∀ x ∈ S, ∀ j ≤ x,
        c < window (x+j) ((2*x)^3) (b+i+j) := by
  classical
  obtain ⟨c,hc,h⟩ := cubic_recovery
  refine ⟨c,hc,?_⟩
  intro S b N hs
  let bad := fun x : ℕ => (range N).filter fun i =>
    window (2*x) ((2*x)^3) (b+x+i) ≤ c
  refine ⟨S.biUnion bad, ?_, ?_⟩
  · have hu : (S.biUnion bad).card ≤ ∑ x ∈ S, (bad x).card := card_biUnion_le
    refine le_trans (Nat.cast_le.mpr hu) ?_
    rw [Nat.cast_sum]
    apply sum_le_sum
    intro x hx
    have := (hs x hx).1
    exact h (2*x) (by omega) (b+x) N
  · intro i hi hn x hx j hj
    have ht : c < window (2*x) ((2*x)^3) (b+x+i) :=
      lt_of_not_ge fun hl => hn (mem_biUnion.mpr
        ⟨x,hx,mem_filter.mpr ⟨mem_range.mpr hi,hl⟩⟩)
    have hw := window_back (b+i+j) (x+j) ((2*x)^3) (x-j)
    rw [show x+j+(x-j) = 2*x by omega, show b+i+j+(x-j) = b+x+i by omega] at hw
    exact ht.trans_le hw

/-- The earliest tested age for translate n-t is max (x+1) t. -/
def Blocked (n x D : ℕ) : Prop :=
  ∀ t : ℕ, 2 ≤ t → t ≤ D → ∃ p : ℕ, p.Prime ∧ p ≤ max (x+1) t ∧
    (p : ℤ) ∣ (n : ℤ) - t

private theorem term_le_window {n x D a : ℕ} (hl : x < a) (hu : a ≤ D)
    (hr : RoughOffset a n) : 1 / (a : ℝ) ≤ window x D n := by
  classical
  unfold window
  have hh : a ∈ Ioc x D := mem_Ioc.mpr ⟨hl,hu⟩
  let f := fun j : ℕ => if RoughOffset j n then 1 / (j : ℝ) else 0
  have ht : f a ≤ ∑ j ∈ Ioc x D, f j := by
    apply single_le_sum _ hh
    intro j _
    unfold f
    split <;> positivity
  change 1 / (a : ℝ) ≤ ∑ j ∈ Ioc x D, f j
  exact le_trans (by simp [f,hr] : 1 / (a : ℝ) ≤ f a) ht

/-- Compress every shift and age into one test per translate.
A positive term anywhere has mass at least 1/D. -/
theorem blocked_of_small {n x D : ℕ} (hx : 0 < x) (hD : x < D)
    (hs : ∀ i < x, window x D (n+i) < 1 / (D : ℝ)) : Blocked n x D := by
  intro t ht hu
  let a := max (x+1) t
  let i := a-t
  have hi : i < x := by unfold i a; omega
  have ha : x < a := by unfold a; omega
  have hd : a ≤ D := by unfold a; omega
  have he : ((n+i : ℕ) : ℤ) - a = (n : ℤ) - t := by unfold i a; omega
  by_contra hn
  have hr : RoughOffset a (n+i) := by
    intro p hp hl hdiv
    rw [he] at hdiv
    exact hn ⟨p,hp,hl,hdiv⟩
  have hw := term_le_window ha hd hr
  have hle : 1 / (D : ℝ) ≤ 1 / (a : ℝ) :=
    one_div_le_one_div_of_le (by exact_mod_cast (show 0 < a by omega)) (by exact_mod_cast hd)
  exact (not_le_of_gt (hs i hi)) (hle.trans hw)

theorem dead_iff_blocked {n x D : ℕ} (hx : 0 < x) (hD : x < D) :
    (∀ i < x, window x D (n+i) = 0) ↔ Blocked n x D := by
  classical
  constructor
  · intro h
    apply blocked_of_small hx hD
    intro i hi
    rw [h i hi]
    exact one_div_pos.mpr (by exact_mod_cast (show 0 < D by omega))
  · intro h i hi
    unfold window
    apply sum_eq_zero
    intro a ha
    obtain ⟨hl,hu⟩ := mem_Ioc.mp ha
    obtain ⟨p,hp,hpa,hdiv⟩ := h (a-i) (by omega) (by omega)
    apply ite_eq_right
    intro hr
    apply hr p hp (by omega)
    rw [show ((n+i : ℕ) : ℤ) - a = (n : ℤ) - ((a-i : ℕ) : ℤ) by omega]
    exact hdiv

/-- The missing primes are computed from one fixed endpoint. -/
def omitted (n y : ℕ) : Finset ℕ :=
  (Nat.primesLE y).filter fun p => ¬ p ∣ n

/-- The alternative to full divisibility must hold at every intermediate
cutoff. The product of the omitted primes would itself escape all blockers
if it lay in [2,y]. -/
theorem omitted_product_gap {n x D : ℕ} (hb : Blocked n x D)
    {y : ℕ} (hl : x < y) (hu : y ≤ D) (hne : (omitted n y).Nonempty) :
    y < ∏ p ∈ omitted n y, p := by
  let M := ∏ p ∈ omitted n y, p
  have hp (p : ℕ) (h : p ∈ omitted n y) := (Nat.mem_primesLE.mp (mem_filter.mp h).1).2
  have hpos : 0 < M := prod_pos fun p h => (hp p h).pos
  obtain ⟨q,hq⟩ := hne
  have hqM : q ∣ M := dvd_prod_of_mem (fun p : ℕ => p) hq
  have h2 : 2 ≤ M := (hp q hq).two_le.trans (Nat.le_of_dvd hpos hqM)
  change y < M
  by_contra! hM
  obtain ⟨p,hp',hle,hdiv⟩ := hb M h2 (hM.trans hu)
  by_cases hn : p ∣ n
  · have hcop : p.Coprime M := Nat.Coprime.prod_right fun r hr =>
      (Nat.coprime_primes hp' (hp r hr)).mpr (fun he => (mem_filter.mp hr).2 (he ▸ hn))
    have hd : (p : ℤ) ∣ (M : ℤ) := by
      simpa using dvd_sub (Int.natCast_dvd_natCast.mpr hn) hdiv
    exact (hp'.coprime_iff_not_dvd.mp hcop) (Int.natCast_dvd_natCast.mp hd)
  · have hpm : p ∈ omitted n y :=
      mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega,hp'⟩,hn⟩
    have hd : p ∣ M := dvd_prod_of_mem (fun r : ℕ => r) hpm
    apply hn
    apply Int.natCast_dvd_natCast.mp
    simpa using dvd_add hdiv (Int.natCast_dvd_natCast.mpr hd)

/-- A single omission through D forces recovery, including when q ≤ x. -/
theorem missing_forces_recovery {n x D q : ℕ} (hx : 0 < x) (hD : x < D)
    (hq : q.Prime) (hqd : q ≤ D) (hm : Missing q D n) :
    ∃ i < x, 1 / (D : ℝ) ≤ window x D (n+i) := by
  by_contra! hs
  have he : omitted n D = {q} := by
    ext p
    rw [mem_singleton]
    constructor
    · intro hp
      obtain ⟨h,hn⟩ := mem_filter.mp hp
      obtain ⟨hl,hp'⟩ := Nat.mem_primesLE.mp h
      by_contra hne
      exact hn (hm.2 p hp' hl hne)
    · rintro rfl
      exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hqd,hq⟩,hm.1⟩
  have hg := omitted_product_gap (blocked_of_small hx hD hs) hD le_rfl
    (by rw [he]; exact singleton_nonempty _)
  rw [he,prod_singleton] at hg
  exact (not_lt_of_ge hqd) hg

/-- Sharpness at the upper boundary. When D itself is the only omission,
the sole contribution is at shift zero and age D. -/
theorem last_prime_profile {n x D : ℕ} (hD : x < D)
    (hp : D.Prime) (hm : Missing D D n) (i : ℕ) (hi : i < x) :
    window x D (n+i) = if i = 0 then 1 / (D : ℝ) else 0 := by
  classical
  have hz (a : ℕ) (ha : a ∈ Ioc x D) (hlt : a-i < D) : ¬ RoughOffset a (n+i) := by
    obtain ⟨hl,hu⟩ := mem_Ioc.mp ha
    obtain ⟨p,hp',hd⟩ := Nat.exists_prime_and_dvd (show a-i ≠ 1 by omega)
    have hle := Nat.le_of_dvd (show 0 < a-i by omega) hd
    have hn := hm.2 p hp' (by omega) (by omega)
    intro hr
    apply hr p hp' (by omega)
    rw [show ((n+i : ℕ) : ℤ) - a = (n : ℤ) - ((a-i : ℕ) : ℤ) by omega]
    exact dvd_sub (Int.natCast_dvd_natCast.mpr hn) (Int.natCast_dvd_natCast.mpr hd)
  unfold window
  by_cases he : i = 0
  · rw [ite_eq_left he, sum_eq_single_of_mem D (mem_Ioc.mpr ⟨hD,le_rfl⟩)]
    · rw [he,Nat.add_zero]
      apply ite_eq_left
      intro p hp' hle hd
      by_cases h : p = D
      · subst p
        apply hm.1
        apply Int.natCast_dvd_natCast.mp
        simpa using dvd_add hd (dvd_refl (D : ℤ))
      · have hn := hm.2 p hp' hle h
        have hpd : (p : ℤ) ∣ (D : ℤ) := by
          simpa using dvd_sub (Int.natCast_dvd_natCast.mpr hn) hd
        exact h ((Nat.prime_dvd_prime_iff_eq hp' hp).mp (Int.natCast_dvd_natCast.mp hpd))
    · intro a ha hne
      have := (mem_Ioc.mp ha).2
      exact ite_eq_right (hz a ha (by omega))
  · rw [ite_eq_right he]
    apply sum_eq_zero
    intro a ha
    have := (mem_Ioc.mp ha).2
    exact ite_eq_right (hz a ha (by omega))

/-- At the adjacent endpoint every prime is omitted. Still the whole
interval is silent except for the last shift, which pays just 1/(x+1). -/
theorem adjacent_profile {b x D : ℕ} (hb : primorial D ∣ b) (hD : x < D) :
    omitted (b+1) D = Nat.primesLE D ∧
    ∀ i < x, window x D (b+1+i) = if i+1 = x then 1 / ((x+1 : ℕ) : ℝ) else 0 := by
  classical
  have hd (p : ℕ) (hp : p.Prime) (hl : p ≤ D) :=
    dvd_trans ((Nat.Prime.dvd_primorial_iff hp).mpr hl) hb
  constructor
  · ext p
    unfold omitted
    rw [mem_filter]
    refine ⟨And.left, fun h => ⟨h,?_⟩⟩
    obtain ⟨hl,hp⟩ := Nat.mem_primesLE.mp h
    intro hn
    exact hp.not_dvd_one ((Nat.dvd_add_right (hd p hp hl)).mp hn)
  · intro i hi
    by_cases he : i+1 = x
    · rw [ite_eq_left he, show b+1+i = b+x by omega]
      unfold window
      rw [sum_eq_single_of_mem (x+1) (mem_Ioc.mpr ⟨by omega,by omega⟩)]
      · apply ite_eq_left
        intro p hp hl hn
        have hpb := hd p hp (by omega)
        have heq : ((b+x : ℕ) : ℤ) - ((x+1 : ℕ) : ℤ) = (b : ℤ) - 1 := by omega
        rw [heq] at hn
        have hone : (p : ℤ) ∣ 1 := by
          simpa using dvd_sub (Int.natCast_dvd_natCast.mpr hpb) hn
        exact hp.not_dvd_one (by exact_mod_cast hone)
      · intro a ha hne
        obtain ⟨hl,hu⟩ := mem_Ioc.mp ha
        obtain ⟨p,hp,hpa⟩ := Nat.exists_prime_and_dvd (show a-x ≠ 1 by omega)
        have hle := Nat.le_of_dvd (show 0 < a-x by omega) hpa
        apply ite_eq_right
        intro hr
        apply hr p hp (by omega)
        rw [show ((b+x : ℕ) : ℤ) - a = (b : ℤ) - ((a-x : ℕ) : ℤ) by omega]
        exact dvd_sub (Int.natCast_dvd_natCast.mpr (hd p hp (by omega)))
          (Int.natCast_dvd_natCast.mpr hpa)
    · rw [ite_eq_right he,show b+1+i = b+(i+1) by omega]
      exact dead_interval hb (by omega)

/-- On the other side of a primorial centre the only surviving ages
are predecessors of primes. Every later shift in the test is silent. -/
theorem preceding_profile {n x D : ℕ} (hb : primorial D ∣ n+1) :
    omitted n D = Nat.primesLE D ∧
    ∀ i < x, window x D (n+i) = if i = 0 then
      ∑ a ∈ Ioc x D, if (a+1).Prime then 1 / (a : ℝ) else 0
      else 0 := by
  classical
  have hd (p : ℕ) (hp : p.Prime) (hl : p ≤ D) :=
    dvd_trans ((Nat.Prime.dvd_primorial_iff hp).mpr hl) hb
  constructor
  · ext p
    unfold omitted
    rw [mem_filter]
    refine ⟨And.left, fun h => ⟨h,?_⟩⟩
    obtain ⟨hl,hp⟩ := Nat.mem_primesLE.mp h
    intro hn
    exact hp.not_dvd_one ((Nat.dvd_add_right hn).mp (hd p hp hl))
  · intro i hi
    by_cases he : i = 0
    · rw [ite_eq_left he,he,Nat.add_zero]
      unfold window
      apply sum_congr rfl
      intro a ha
      obtain ⟨hl,hu⟩ := mem_Ioc.mp ha
      have hh (p : ℕ) (hp : p.Prime) (hle : p ≤ a) :
          (p : ℤ) ∣ (n : ℤ) - a ↔ p ∣ a+1 := by
        have hn := Int.natCast_dvd_natCast.mpr (hd p hp (hle.trans hu))
        rw [show (n : ℤ) - a = ((n+1 : ℕ) : ℤ) - ((a+1 : ℕ) : ℤ) by omega]
        constructor
        · intro h
          apply Int.natCast_dvd_natCast.mp
          simpa only [sub_sub_cancel] using dvd_sub hn h
        · intro h
          exact dvd_sub hn (Int.natCast_dvd_natCast.mpr h)
      refine if_congr ?_ rfl rfl
      constructor
      · intro hr
        obtain ⟨p,hp,hdiv⟩ := Nat.exists_prime_and_dvd (show a+1 ≠ 1 by omega)
        have hle := Nat.le_of_dvd (show 0 < a+1 by omega) hdiv
        by_cases heq : p = a+1
        · rwa [← heq]
        · exact (hr p hp (by omega) ((hh p hp (by omega)).mpr hdiv)).elim
      · intro hp p hp' hle hdiv
        have := (Nat.prime_dvd_prime_iff_eq hp' hp).mp ((hh p hp' hle).mp hdiv)
        omega
    · rw [ite_eq_right he,show n+i = n+1+(i-1) by omega]
      exact dead_interval hb (by omega)

/-- Exact arithmetic criterion for total failure one step before a centre. -/
theorem preceding_dead_iff {n x D : ℕ} (hb : primorial D ∣ n+1) (hx : 0 < x) :
    (∀ i < x, window x D (n+i) = 0) ↔
      ∀ p : ℕ, x+1 < p → p ≤ D+1 → ¬ p.Prime := by
  classical
  have hw := (preceding_profile (x := x) hb).2
  constructor
  · intro h p hl hu hp
    have he := hw 0 hx
    rw [h 0 hx,ite_eq_left rfl] at he
    let f := fun a : ℕ => if (a+1).Prime then 1 / (a : ℝ) else 0
    have ht : f (p-1) ≤ ∑ a ∈ Ioc x D, f a := by
      apply single_le_sum _ (mem_Ioc.mpr ⟨by omega, by omega⟩ : p-1 ∈ Ioc x D)
      intro a _
      unfold f
      split <;> positivity
    have hf : 0 < f (p-1) := by
      unfold f
      rw [ite_eq_left (show (p-1+1).Prime by rwa [Nat.sub_add_cancel (by omega : 1 ≤ p)])]
      exact one_div_pos.mpr (by exact_mod_cast (show 0 < p-1 by omega))
    exact (ne_of_lt (hf.trans_le ht)) he
  · intro h i hi
    rw [hw i hi]
    split
    · apply sum_eq_zero
      intro a ha
      obtain ⟨hl,hu⟩ := mem_Ioc.mp ha
      exact ite_eq_right (h (a+1) (by omega) (by omega))
    · rfl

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
#print axioms Erdos460.UniformIntervals.transport_bound
#print axioms Erdos460.UniformIntervals.lost_prime
#print axioms Erdos460.UniformIntervals.tested_one
#print axioms Erdos460.UniformIntervals.many_shifts
#print axioms Erdos460.UniformIntervals.low_obstruction
#print axioms Erdos460.UniformIntervals.transport_fails
#print axioms Erdos460.UniformIntervals.missing_exists
#print axioms Erdos460.UniformIntervals.missing_ages
#print axioms Erdos460.UniformIntervals.missing_bound
#print axioms Erdos460.UniformIntervals.first_missing_iff
#print axioms Erdos460.UniformIntervals.missing_growth
#print axioms Erdos460.UniformIntervals.harmonic_packing
#print axioms Erdos460.UniformIntervals.primorial_power_bound
#print axioms Erdos460.UniformIntervals.missing_power_bound
#print axioms Erdos460.UniformIntervals.power_tail_iff
#print axioms Erdos460.UniformIntervals.window_variance
#print axioms Erdos460.UniformIntervals.cubic_mean
#print axioms Erdos460.UniformIntervals.cubic_recovery
#print axioms Erdos460.UniformIntervals.paid_mass
#print axioms Erdos460.UniformIntervals.rough_of_many_paid
#print axioms Erdos460.UniformIntervals.simultaneous_cubic
#print axioms Erdos460.UniformIntervals.window_back
#print axioms Erdos460.UniformIntervals.staggered_mass
#print axioms Erdos460.UniformIntervals.rough_of_staggered
#print axioms Erdos460.UniformIntervals.dead_interval
#print axioms Erdos460.UniformIntervals.simultaneous_intervals
#print axioms Erdos460.UniformIntervals.blocked_of_small
#print axioms Erdos460.UniformIntervals.dead_iff_blocked
#print axioms Erdos460.UniformIntervals.omitted_product_gap
#print axioms Erdos460.UniformIntervals.missing_forces_recovery
#print axioms Erdos460.UniformIntervals.last_prime_profile
#print axioms Erdos460.UniformIntervals.adjacent_profile
#print axioms Erdos460.UniformIntervals.preceding_profile
#print axioms Erdos460.UniformIntervals.preceding_dead_iff
