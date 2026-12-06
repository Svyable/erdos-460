module
public import Mathlib
public import ErdosAverageCertificates.Main.UnconditionalAverageOrder

@[expose] public section


/-! Erdős 460: proper-only truncated reciprocal sums.
The finite translated greedy rule covers both conventions described in
the problem discussion. This is not a solution of the full truncated question. -/


open scoped BigOperators
open Filter
namespace Erdos460

/-- A number has no prime factor at most the cutoff (1 is always rough). -/
def Rough (m y : ℕ) : Prop :=
  m = 1 ∨ ∀ p : ℕ, p.Prime → p ∣ m → y < p

/-- Translated integers m=n-a corresponding to the forced rough offsets. -/
noncomputable def roughSet (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico 1 n).filter fun m ↦ Rough m (n - m)

/-- Pairwise coprime translated integers in [1,n). -/
def Admissible (n : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ Finset.Ico 1 n ∧ (A : Set ℕ).Pairwise Nat.Coprime

/-- Exact finite greedy rule in translated coordinates. Larger m means
an earlier offset. With includeZero=true the initial translated integer
n is also required to be coprime to each selected m. -/
def Greedy (includeZero : Bool) (n : ℕ) (A : Finset ℕ) : Prop :=
  Admissible n A ∧
  (∀ m ∈ A, includeZero = true → Nat.Coprime m n) ∧
  ∀ m ∈ Finset.Ico 1 n, (includeZero = true → Nat.Coprime m n) →
    (∀ b ∈ A, m < b → Nat.Coprime m b) → m ∈ A

/-- Shifted reciprocal weight of the translated set. -/
noncomputable def weight (n : ℕ) (A : Finset ℕ) : ℝ :=
  ∑ m ∈ A, 1 / ((n - m : ℕ) : ℝ)

/-- The proper-only sum: the selected offsets with a prime divisor of
their translate no larger than the offset. -/
noncomputable def properWeight (n : ℕ) (A : Finset ℕ) : ℝ :=
  weight n (A \ roughSet n)

open ErdosAverageCertificates

private theorem exists_greedyOn (k : ℕ) :
    ∀ U : Finset ℕ, (∀ x ∈ U, x < k) →
      ∃ A : Finset ℕ, A ⊆ U ∧ (A : Set ℕ).Pairwise Nat.Coprime ∧
        ∀ x ∈ U, (∀ y ∈ A, x < y → Nat.Coprime x y) → x ∈ A := by
  classical
  induction k with
  | zero =>
    intro U hU
    refine ⟨∅, by simp, ?_, ?_⟩
    · simp
    · intro x hx _
      exact (Nat.not_lt_zero x (hU x hx)).elim
  | succ k ih =>
    intro U hU
    by_cases hk : k ∈ U
    · let V := U.filter (fun x ↦ x < k ∧ Nat.Coprime x k)
      have hv : ∀ x ∈ V, x < k := by
        intro x hx
        exact (Finset.mem_filter.mp hx).2.1
      obtain ⟨A, hAs, hAp, hAg⟩ := ih V hv
      have hAU : A ⊆ U := fun x hx ↦ (Finset.mem_filter.mp (hAs hx)).1
      have hAc : ∀ x ∈ A, Nat.Coprime x k := fun x hx ↦
        (Finset.mem_filter.mp (hAs hx)).2.2
      refine ⟨insert k A, ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hk
        · exact hAU hx
      · intro x hx y hy hxy
        change x ∈ insert k A at hx
        change y ∈ insert k A at hy
        rcases Finset.mem_insert.mp hx with hxe | hxA
        · rcases Finset.mem_insert.mp hy with hye | hyA
          · exact (hxy (hxe.trans hye.symm)).elim
          · rw [hxe]
            exact (hAc y hyA).symm
        · rcases Finset.mem_insert.mp hy with hye | hyA
          · rw [hye]
            exact hAc x hxA
          · exact hAp hxA hyA hxy
      · intro x hx hcop
        by_cases heq : x = k
        · simp [heq]
        have hxk : x < k := by have := hU x hx; omega
        have hxc : Nat.Coprime x k :=
          hcop k (Finset.mem_insert_self _ _) hxk
        have hxV : x ∈ V := Finset.mem_filter.mpr ⟨hx, hxk, hxc⟩
        exact Finset.mem_insert_of_mem
          (hAg x hxV (fun y hy hxy ↦ hcop y (Finset.mem_insert_of_mem hy) hxy))
    · apply ih U
      intro x hx
      have h := hU x hx
      have hne : x ≠ k := fun he ↦ hk (he ▸ hx)
      omega

/-- A finite greedy set exists for every input and both initial conventions. -/
theorem greedy_exists (b : Bool) (n : ℕ) : ∃ A : Finset ℕ, Greedy b n A := by
  classical
  let U := (Finset.Ico 1 n).filter (fun m ↦ b = true → Nat.Coprime m n)
  have hU : ∀ x ∈ U, x < n := by
    intro x hx
    exact (Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1).2
  obtain ⟨A, hAs, hAp, hAg⟩ := exists_greedyOn n U hU
  refine ⟨A, ⟨?_, hAp⟩, ?_, ?_⟩
  · intro x hx
    exact (Finset.mem_filter.mp (hAs hx)).1
  · intro x hx
    exact (Finset.mem_filter.mp (hAs hx)).2
  · intro x hx hzero hcop
    exact hAg x (Finset.mem_filter.mpr ⟨hx, hzero⟩) hcop


private theorem rough_coprime_later {n m b : ℕ} (hm : Rough m (n-m))
    (hmb : m < b) (hbn : b ≤ n) : Nat.Coprime m b := by
  by_contra hc
  obtain ⟨p, hp, hpm, hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  have hgap : p ∣ b - m := Nat.dvd_sub hpb hpm
  have hle : p ≤ b - m := Nat.le_of_dvd (Nat.sub_pos_of_lt hmb) hgap
  have hle' : p ≤ n - m := by omega
  rcases hm with hOne | hDiv
  · subst m
    exact hp.not_dvd_one hpm
  · exact (not_lt_of_ge hle') (hDiv p hp hpm)

theorem rough_forced {b : Bool} {n : ℕ} {A : Finset ℕ}
    (h : Greedy b n A) : roughSet n ⊆ A := by
  classical
  intro m hm
  have hm' : m ∈ Finset.Ico 1 n ∧ Rough m (n - m) := by
    simpa only [roughSet, Finset.mem_filter] using hm
  have hmn : m < n := (Finset.mem_Ico.mp hm'.1).2
  apply h.2.2 m hm'.1
  · intro _
    exact rough_coprime_later hm'.2 hmn le_rfl
  · intro a ha hma
    exact rough_coprime_later hm'.2 hma
      (Finset.mem_Ico.mp (h.1.1 ha)).2.le

private theorem roughSet_eq (n : ℕ) :
    roughSet n = ErdosAverageCertificates.selfRoughSet n := by
  classical
  unfold roughSet ErdosAverageCertificates.selfRoughSet
  apply Finset.filter_congr
  intro m _
  unfold Rough ErdosAverageCertificates.IsRough
  rfl

private theorem rough_weight_eq (n : ℕ) :
    weight n (roughSet n) = ErdosAverageCertificates.selfRoughSum n := by
  rw [roughSet_eq]
  change ErdosAverageCertificates.shiftedWeightR n
    (ErdosAverageCertificates.selfRoughSet n) = _
  rw [← ErdosAverageCertificates.cast_shiftedWeightQ]
  rfl

private theorem proper_nonneg (n : ℕ) (A : Finset ℕ) :
    0 ≤ properWeight n A := by
  unfold properWeight weight
  exact Finset.sum_nonneg (fun _ _ ↦ by positivity)

private theorem proper_le_gap {n : ℕ} {A : Finset ℕ}
    (hA : Admissible n A) (hR : roughSet n ⊆ A) :
    properWeight n A ≤ extremal n - selfRoughSum n := by
  have hsum : properWeight n A + weight n (roughSet n) = weight n A := by
    unfold properWeight weight
    exact Finset.sum_sdiff hR
  have hAdm : ErdosAverageCertificates.Admissible n A := hA
  have hExt : weight n A ≤ extremal n :=
    attainableWeight_le_extremal (n := n) (x := weight n A) ⟨A, hAdm, rfl⟩
  rw [rough_weight_eq] at hsum
  linarith

theorem proper_mean :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ (A : ℕ → Finset ℕ),
      (∀ n, Admissible n (A n) ∧ roughSet n ⊆ A n) →
      ∀ N ≥ N₀, (∑ n ∈ Finset.Icc 1 N, properWeight n (A n)) ≤ C * N := by
  obtain ⟨C₁, hC₁, N₁, h₁⟩ := averageOrder_unconditional
  obtain ⟨C₂, hC₂, N₂, h₂⟩ := lowerMean_unconditional
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, max N₁ N₂, ?_⟩
  intro A hA N hN
  have hu := linearError_upper (h₁ N ((le_max_left _ _).trans hN))
  have hl := linearError_lower (h₂ N ((le_max_right _ _).trans hN))
  calc
    (∑ n ∈ Finset.Icc 1 N, properWeight n (A n)) ≤
        ∑ n ∈ Finset.Icc 1 N, (extremal n - selfRoughSum n) :=
      Finset.sum_le_sum (fun n _ ↦ proper_le_gap (hA n).1 (hA n).2)
    _ = extremalPartialSum N - selfRoughPartialSum N := by
      simp only [Finset.sum_sub_distrib, extremalPartialSum, selfRoughPartialSum]
    _ ≤ (C₁ + C₂) * N := by linarith

theorem greedy_proper_bounded_subsequence :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : Bool) (A : ℕ → Finset ℕ),
      (∀ n, Greedy b n (A n)) →
      ∀ K : ℕ, ∃ n ≥ K, properWeight n (A n) ≤ C := by
  obtain ⟨C, hC, N₀, hmean⟩ := proper_mean
  refine ⟨2*C+1, by positivity, ?_⟩
  intro b A hA K
  let m := max K N₀ + 1
  have hm : 0 < m := by dsimp [m]; omega
  have hKm : K ≤ m := by dsimp [m]; omega
  have hNm : N₀ ≤ 2*m := by dsimp [m]; omega
  by_contra hn
  push_neg at hn
  have hsub : Finset.Ioc m (2*m) ⊆ Finset.Icc 1 (2*m) := by
    intro n hn'
    have h' := Finset.mem_Ioc.mp hn'
    exact Finset.mem_Icc.mpr ⟨by omega, h'.2⟩
  have hblock :
      (∑ n ∈ Finset.Ioc m (2*m), properWeight n (A n)) ≤
        ∑ n ∈ Finset.Icc 1 (2*m), properWeight n (A n) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun n _ _ ↦ proper_nonneg n (A n))
  have hlow : (m : ℝ) * (2*C+1) ≤
      ∑ n ∈ Finset.Ioc m (2*m), properWeight n (A n) := by
    calc
      (m : ℝ) * (2*C+1) = ∑ _n ∈ Finset.Ioc m (2*m), (2*C+1) := by
        simp [show 2*m-m=m by omega, nsmul_eq_mul] <;> ring
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro n hmem
        have hKn : K ≤ n := hKm.trans (Finset.mem_Ioc.mp hmem).1.le
        exact le_of_lt (hn n hKn)
  have hu := hmean A (fun n ↦ ⟨(hA n).1, rough_forced (hA n)⟩) (2*m) hNm
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  push_cast at hu
  nlinarith

theorem greedy_proper_not_tendsto (b : Bool) (A : ℕ → Finset ℕ)
    (hA : ∀ n, Greedy b n (A n)) :
    ¬ Tendsto (fun n ↦ properWeight n (A n)) atTop atTop := by
  intro h
  obtain ⟨C, _, hbounded⟩ := greedy_proper_bounded_subsequence
  obtain ⟨K, hK⟩ := eventually_atTop.1 (tendsto_atTop.1 h (C+1))
  obtain ⟨n, hn, hle⟩ := hbounded b A hA K
  have hge := hK n hn
  linarith

end Erdos460
