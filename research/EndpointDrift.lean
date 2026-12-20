/-
Copyright 2026 Sven Hardy Benson
SPDX-License-Identifier: MIT
-/
import SharedSlots

open Finset
namespace Erdos460.Quotient
open ProblemSpec
noncomputable section
open scoped Classical

/-- Only count prime divisors whose translates were still live two steps back. -/
def deaths (N : ℕ) : Finset ℕ :=
  (Ico 3 N).filter fun p => p.Prime ∧ p ∣ N ∧ N-p ∈ roughSet (N-2)

def toll (N : ℕ) : ℝ := ∑ p ∈ deaths N, 1/(p:ℝ)

private theorem parity_live {n m : ℕ} (e : n % 2 = 0) (h : m ∈ roughSet n) :
    m % 2 = 1 := by
  obtain ⟨hi,hr⟩ := mem_filter.mp h
  obtain ⟨_,_⟩ := mem_Ico.mp hi
  by_contra bad
  rcases hr with rfl | hr
  · omega
  have := hr 2 Nat.prime_two (by omega)
  omega

private theorem odd_factor {p m : ℕ} (hm : m % 2 = 1) (h : p ∣ m) :
    p % 2 = 1 := by
  by_contra bad
  have d : 2 ∣ m := dvd_trans (by omega : 2 ∣ p) h
  omega

/-- Exact two-step losses, including the old roughness condition. -/
theorem death_iff {n m : ℕ} (e : n % 2 = 0) :
    m ∈ roughSet n \ roughSet (n+2) ↔ m < n ∧ n+2-m ∈ deaths (n+2) := by
  have step : m ∈ roughSet n → m ∉ roughSet (n+2) →
      (n+2-m).Prime ∧ n+2-m ∣ n+2 := by
    intro h bad
    have odd := parity_live e h
    obtain ⟨hi,hr⟩ := mem_filter.mp h
    obtain ⟨lo,lt⟩ := mem_Ico.mp hi
    have fail : ¬ Rough m (n+2-m) := fun r =>
      bad (mem_filter.mpr ⟨mem_Ico.mpr ⟨lo,by omega⟩,r⟩)
    unfold Rough at fail
    push Not at fail
    obtain ⟨ne,p,hp,hd,le⟩ := fail
    have old := (hr.resolve_left ne) p hp hd
    have := odd_factor odd hd
    have eq : n+2-m = p := by omega
    rw [eq]
    exact ⟨hp,by simpa only [show m+p = n+2 by omega] using dvd_add hd (dvd_refl p)⟩
  constructor
  · intro h
    obtain ⟨old,bad⟩ := mem_sdiff.mp h
    obtain ⟨lo,lt⟩ := mem_Ico.mp (mem_filter.mp old).1
    obtain ⟨pr,d⟩ := step old bad
    refine ⟨lt,mem_filter.mpr ⟨mem_Ico.mpr (by constructor <;> omega),pr,d,?_⟩⟩
    rwa [show n+2-(n+2-m) = m by omega, Nat.add_sub_cancel]
  · rintro ⟨lt,h⟩
    obtain ⟨_,pr,d,old⟩ := mem_filter.mp h
    rw [show n+2-(n+2-m) = m by omega, Nat.add_sub_cancel] at old
    refine mem_sdiff.mpr ⟨old,fun live => ?_⟩
    have dm := Nat.dvd_sub d (dvd_refl (n+2-m))
    rw [show n+2-(n+2-m) = m by omega] at dm
    rcases (mem_filter.mp live).2 with rfl | r
    · exact pr.not_dvd_one dm
    · exact (lt_irrefl _) (r _ pr dm)

private theorem hole {n : ℕ} (hn : 10 ≤ n) (e : n % 2 = 0) :
    ∃ m : ℕ, 1 < m ∧ m < n ∧ m % 2 = 1 ∧ m ∉ roughSet n ∧ n-m ≤ 7 := by
  have aux : ∃ m : ℕ, 1 < m ∧ m % 2 = 1 ∧ 3 ∣ m ∧ m+3 ≤ n ∧ n ≤ m+7 := by
    by_cases h : n % 3 = 0
    · exact ⟨n-3,by omega⟩
    by_cases k : n % 3 = 1
    · exact ⟨n-7,by omega⟩
    · exact ⟨n-5,by omega⟩
  obtain ⟨m,lo,odd,d,hi,b⟩ := aux
  refine ⟨m,lo,by omega,odd,?_,by omega⟩
  intro h
  rcases (mem_filter.mp h).2 with rfl | r
  · omega
  · have := r 3 Nat.prime_three d
    omega

private theorem damping {n : ℕ} (hn : 10 ≤ n) (e : n % 2 = 0) :
    forcedWeight n + 2/63 ≤ weight (n+2) (roughSet n) + 1 := by
  let S := (Ico 1 n).filter fun m => m % 2 = 1
  let f := fun m : ℕ => 1 / ((n+2-m : ℕ) : ℝ)
  let g := fun m : ℕ => 1 / ((n-m : ℕ) : ℝ)
  have sub : S.image (fun m => m+2) ⊆ insert (n+1) S := by
    intro x hx
    obtain ⟨m,h,rfl⟩ := mem_image.mp hx
    obtain ⟨hi,odd⟩ := mem_filter.mp h
    obtain ⟨lo,lt⟩ := mem_Ico.mp hi
    simp only [mem_insert, S, mem_filter, mem_Ico]
    omega
  have cap := sum_le_sum_of_subset_of_nonneg (f := f) sub
    (fun i _ _ => by unfold f; positivity)
  have out : n+1 ∉ S := by simp [S]
  rw [sum_image (by intro a _ b _ h; exact Nat.add_right_cancel h),
    sum_insert out] at cap
  have shift : (fun m => f (m+2)) = g := by
    funext m
    simp [f,g]
  rw [shift,show f (n+1) = 1 by simp [f,show n+2-(n+1) = 1 by omega]] at cap
  obtain ⟨x,lo,lt,odd,miss,b⟩ := hole hn e
  have incl : insert x (roughSet n) ⊆ S := by
    intro i hi
    rcases mem_insert.mp hi with rfl | h
    · exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,lt⟩,odd⟩
    · exact mem_filter.mpr ⟨(mem_filter.mp h).1,parity_live e h⟩
  have loss := sum_le_sum_of_subset_of_nonneg (f := fun m => g m - f m) incl
    (by
      intro i hi _
      have h := (mem_Ico.mp (mem_filter.mp hi).1).2
      apply sub_nonneg.mpr
      apply one_div_le_one_div_of_le
      · exact_mod_cast (show 0 < n-i by omega)
      · exact_mod_cast (show n-i ≤ n+2-i by omega))
  rw [sum_insert miss,sum_sub_distrib,sum_sub_distrib] at loss
  have c : 2/63 ≤ g x - f x := by
    unfold g f
    rw [show n+2-x = n-x+2 by omega]
    have pos : 1 ≤ n-x := by omega
    generalize n-x = a at pos b ⊢
    interval_cases a <;> norm_num
  change (∑ i ∈ roughSet n, g i) + 2/63 ≤ (∑ i ∈ roughSet n, f i) + 1
  linarith only [loss,cap,c]

theorem two_step {n : ℕ} (hn : 10 ≤ n) (e : n % 2 = 0) :
    forcedWeight n + 2/63 ≤ forcedWeight (n+2) + toll (n+2) := by
  let f := fun m : ℕ => 1 / ((n+2-m : ℕ) : ℝ)
  let A := roughSet n
  let B := roughSet (n+2)
  have cost : (∑ m ∈ A \ B, f m) ≤ toll (n+2) := by
    have sub : (A \ B).image (fun m => n+2-m) ⊆ deaths (n+2) := by
      intro x hx
      obtain ⟨m,hm,rfl⟩ := mem_image.mp hx
      exact ((death_iff e).mp hm).2
    have inj : Set.InjOn (fun m => n+2-m) ↑(A \ B) := by
      intro i hi j hj eq
      have := ((death_iff e).mp hi).1
      have := ((death_iff e).mp hj).1
      dsimp at eq
      omega
    unfold toll
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => 1/(p:ℝ))
      sub (fun _ _ _ => by positivity))
    rw [sum_image inj]
  have fresh : n+1 ∈ B := by
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,Or.inr ?_⟩
    intro p hp _
    have := hp.two_le
    omega
  have sub : insert (n+1) (A ∩ B) ⊆ B :=
    insert_subset fresh inter_subset_right
  have out : n+1 ∉ A ∩ B := by
    intro h
    have := (mem_Ico.mp (mem_filter.mp (mem_inter.mp h).1).1).2
    omega
  have gain := sum_le_sum_of_subset_of_nonneg (f := f) sub
    (fun _ _ _ => by unfold f; positivity)
  rw [sum_insert out,show f (n+1) = 1 by simp [f,show n+2-(n+1) = 1 by omega]] at gain
  have damp := damping hn e
  change forcedWeight n + 2/63 ≤ (∑ i ∈ A, f i) + 1 at damp
  change forcedWeight n + 2/63 ≤ (∑ i ∈ B, f i) + toll (n+2)
  have split : (∑ i ∈ A \ B, f i) + (∑ i ∈ A ∩ B, f i) = ∑ i ∈ A, f i := by
    have dis : Disjoint (A \ B) (A ∩ B) := by
      exact disjoint_left.mpr fun _ h k => (mem_sdiff.mp h).2 (mem_inter.mp k).2
    have eq : (A \ B) ∪ (A ∩ B) = A := by
      ext i
      simp only [mem_union,mem_sdiff,mem_inter]
      tauto
    rw [← sum_union dis,eq]
  linarith only [split,damp,cost,gain]

theorem odd_transfer {n : ℕ} (e : n % 2 = 0) :
    forcedWeight n ≤ 2 * forcedWeight (n+1) := by
  have sub : roughSet n ⊆ roughSet (n+1) := by
    intro m h
    have odd := parity_live e h
    obtain ⟨hi,hr⟩ := mem_filter.mp h
    obtain ⟨lo,lt⟩ := mem_Ico.mp hi
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨lo,by omega⟩,?_⟩
    rcases hr with rfl | r
    · exact Or.inl rfl
    refine Or.inr fun p hp d => ?_
    have := r p hp d
    have := odd_factor odd d
    omega
  unfold forcedWeight weight
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := fun m : ℕ =>
    2 * (1 / ((n+1-m : ℕ) : ℝ))) sub (fun _ _ _ => by positivity))
  apply sum_le_sum
  intro m hm
  have := (mem_Ico.mp (mem_filter.mp hm).1).2
  have p : (0:ℝ) < ↑(n-m) := by exact_mod_cast (show 0 < n-m by omega)
  have q : (0:ℝ) < ↑(n+1-m) := by exact_mod_cast (show 0 < n+1-m by omega)
  rw [← mul_div_assoc, mul_one,div_le_div_iff₀ p q,one_mul]
  exact_mod_cast (show n+1-m ≤ 2*(n-m) by omega)

/-- The only endpoints requiring an additive gap estimate are even,
with substantial simultaneous live losses. -/
theorem roughDiverges_iff_heavy (b : Bool) :
    RoughDiverges b ↔ ∀ C : ℝ, ∃ K : ℕ, ∀ n ≥ K, n % 2 = 0 →
      1/63 ≤ toll n → later n + C < firstGap n := by
  constructor
  · intro h C
    obtain ⟨K,hK⟩ := (roughDiverges_iff_additive b).mp h C
    exact ⟨K,fun n hn _ _ => hK n hn⟩
  intro h C
  obtain ⟨J,hJ⟩ := exists_nat_gt (126 * |C|)
  obtain ⟨K,hK⟩ := h ((J:ℝ)/63)
  have drift : ∀ j : ℕ, j ≤ J → ∀ n ≥ K+10+2*j, n % 2 = 0 →
      (j:ℝ)/63 ≤ forcedWeight n := by
    intro j
    induction j with
    | zero =>
      intro _ n _ _
      simp only [Nat.cast_zero,zero_div]
      unfold forcedWeight weight
      exact sum_nonneg fun _ _ => by positivity
    | succ j ih =>
      intro hj n hn e
      by_cases heavy : 1/63 ≤ toll n
      · have gapHigh := hK n (by omega) e heavy
        have np : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
        have inv : 1/(n:ℝ) ≤ 1 :=
          (div_le_iff₀ (by linarith : (0:ℝ) < n)).mpr (by linarith)
        have jp : ((j+1:ℕ):ℝ) ≤ J := by exact_mod_cast hj
        linarith only [gapHigh,inv,jp,slot_balance (by omega : 1 ≤ n)]
      · have prev := ih (by omega) (n-2) (by omega) (by omega)
        have step := two_step (by omega : 10 ≤ n-2) (by omega)
        rw [show n-2+2 = n by omega] at step
        rw [Nat.cast_succ]
        linarith only [prev,step,heavy]
  refine ⟨K+11+2*J,?_⟩
  intro n hn _ _
  change C < forcedWeight n
  by_cases e : n % 2 = 0
  · linarith only [drift J le_rfl n (by omega) e,hJ,le_abs_self C,abs_nonneg C]
  · have step := odd_transfer (by omega : (n-1) % 2 = 0)
    rw [show n-1+1 = n by omega] at step
    linarith only [drift J le_rfl (n-1) (by omega) (by omega),step,hJ,le_abs_self C]

/-- Every backward interval in the upper half has to pay the accumulated
drift, up to a single error independent of interval length. -/
def Saturated (ε : ℝ) (n : ℕ) : Prop :=
  ∀ k : ℕ, 4*k ≤ n →
    (k:ℝ)*(2/63) ≤ ε + ∑ i ∈ range k, toll (n-2*i)

theorem cumulative {n k : ℕ} (e : n % 2 = 0) (hn : 10+2*k ≤ n) :
    forcedWeight (n-2*k) + (k:ℝ)*(2/63) ≤
      forcedWeight n + ∑ i ∈ range k, toll (n-2*i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have step := two_step (by omega : 10 ≤ n-2*(k+1)) (by omega)
    rw [show n-2*(k+1)+2 = n-2*k by omega] at step
    rw [sum_range_succ,Nat.cast_succ]
    linarith only [step,ih (by omega)]

/-- A single endpoint must meet all the interval constraints at once.
The tolerance can be arbitrarily small and does not grow with k. -/
theorem roughDiverges_iff_saturated (b : Bool) {ε : ℝ} (he : 0 < ε) :
    RoughDiverges b ↔ ∀ C : ℝ, ∃ K : ℕ, ∀ n ≥ K, n % 2 = 0 →
      Saturated ε n → later n + C < firstGap n := by
  constructor
  · intro h C
    obtain ⟨K,hK⟩ := (roughDiverges_iff_additive b).mp h C
    exact ⟨K,fun n hn _ _ => hK n hn⟩
  intro h C
  obtain ⟨J,hJ⟩ := exists_nat_gt (2 * |C| / ε)
  have big := (div_lt_iff₀ he).mp hJ
  obtain ⟨K,hK⟩ := h ((J:ℝ)*ε)
  have drift : ∀ j : ℕ, j ≤ J → ∃ M : ℕ, ∀ n ≥ M, n % 2 = 0 →
      (j:ℝ)*ε ≤ forcedWeight n := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨0,?_⟩
      intro n _ _
      simp only [Nat.cast_zero,zero_mul]
      unfold forcedWeight weight
      exact sum_nonneg fun _ _ => by positivity
    | succ j ih =>
      intro hj
      obtain ⟨M,hM⟩ := ih (by omega)
      refine ⟨K+20+2*M,?_⟩
      intro n hn e
      by_cases sat : Saturated ε n
      · have high := hK n (by omega) e sat
        have np : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
        have inv : 1/(n:ℝ) ≤ 1 :=
          (div_le_iff₀ (by linarith : (0:ℝ) < n)).mpr (by linarith)
        have jp : ((j+1:ℕ):ℝ) ≤ J := by exact_mod_cast hj
        linarith only [high,inv,mul_le_mul_of_nonneg_right jp he.le,
          slot_balance (by omega : 1 ≤ n)]
      · unfold Saturated at sat
        push Not at sat
        obtain ⟨k,hk,bad⟩ := sat
        have prev := hM (n-2*k) (by omega) (by omega)
        have step := cumulative (k := k) e (by omega)
        rw [Nat.cast_succ]
        linarith only [prev,step,bad]
  obtain ⟨M,hM⟩ := drift J le_rfl
  refine ⟨M+1,?_⟩
  intro n hn _ _
  change C < forcedWeight n
  by_cases e : n % 2 = 0
  · linarith only [hM n (by omega) e,big,le_abs_self C,abs_nonneg C]
  · have step := odd_transfer (by omega : (n-1) % 2 = 0)
    rw [show n-1+1 = n by omega] at step
    linarith only [hM (n-1) (by omega) (by omega),step,big,le_abs_self C]

end
end Erdos460.Quotient
#print axioms Erdos460.Quotient.death_iff
#print axioms Erdos460.Quotient.two_step
#print axioms Erdos460.Quotient.odd_transfer
#print axioms Erdos460.Quotient.roughDiverges_iff_heavy
#print axioms Erdos460.Quotient.cumulative
#print axioms Erdos460.Quotient.roughDiverges_iff_saturated
