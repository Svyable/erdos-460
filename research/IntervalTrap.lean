import research.LongReturnTrap
import research.HeightCharge

open Finset
namespace Erdos460.HeightCharge
open SixReturns

/-- Even the sharpened height test cannot pay a prime below the
logarithmic horizon when the translate still has exponentially many returns. -/
theorem below_horizon {q m n D : ℕ} (h : q ∈ m.primeFactors) (le : q ≤ D)
    (large : D*4^D ≤ m) : ¬ Cheap 1 n m q := by
  have pr := (Nat.mem_primeFactors.mp h).1
  have u : 4^D ≤ m/q := by
    apply (Nat.le_div_iff_mul_le pr.pos).mpr
    rw [mul_comm]
    exact (Nat.mul_le_mul_right _ le).trans large
  have log4 : 1 < Real.log 4 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    exact Real.exp_one_lt_d9.trans (by norm_num)
  have dp : 0 < (D:ℝ) := by exact_mod_cast pr.pos.trans_le le
  have high : (q:ℝ) < (harmonic (m/q) : ℝ) := by
    calc
      _ ≤ (D:ℝ) := by exact_mod_cast le
      _ < (D:ℝ) * Real.log 4 := by nlinarith
      _ = Real.log ((4:ℝ)^D) := (Real.log_pow _ _).symm
      _ ≤ Real.log ((m/q:ℕ) + (1:ℝ)) :=
        Real.log_le_log (by positivity) (by exact_mod_cast (show 4^D ≤ m/q+1 by omega))
      _ ≤ _ := by simpa only [Nat.cast_add,Nat.cast_one] using log_add_one_le_harmonic (m/q)
  have cp : 1 ≤ (m.primeFactors.card:ℝ) := by exact_mod_cast card_pos.mpr ⟨q,h⟩
  intro bad
  unfold Cheap at bad
  rw [one_mul] at bad
  apply high.not_ge
  apply le_trans _ bad
  have hn : 0 ≤ (harmonic (m/q) : ℝ) := le_trans (by positivity) high.le
  apply le_trans (le_mul_of_one_le_right hn cp)
  exact le_mul_of_one_le_right (by positivity) (by simp)

/-- Arbitrary hard mass with a bounded selected prefix in every interval
of length 2*4^D starting at X ≥ D+D*4^D. The same probes survive in
every larger test window. -/
theorem hard_intervals (C : ℝ) (K : ℕ) :
    ∃ D ≥ K, ∀ X ≥ D+D*4^D, ∃ n, X < n ∧ n < X+2*4^D ∧ 2 ∣ n ∧ D < n ∧
      ∀ A, Greedy true n A →
        weight n (A.filter fun m => 26 < n-m ∧ n-m ≤ D) ≤ (2:ℝ)^26 ∧
        ∀ Y ≥ D, C < mass 0 (hard n 0 Y A) := by
  classical
  obtain ⟨D,dk,b,P,h⟩ := LongReturnTrap.trap_intervals 12 (C+2^26) K
  refine ⟨D,dk,?_⟩
  intro X hx
  obtain ⟨n,lo,hi,lp,dn,ev,_,bl,big,data,f⟩ := h X (by omega)
  refine ⟨n,lo,hi,ev,dn,?_⟩
  intro A G
  obtain ⟨_,cap,far⟩ := f A G
  constructor
  · apply le_trans _ cap
    unfold weight
    apply sum_le_sum_of_subset_of_nonneg _ (by intros; positivity)
    intro m hm
    obtain ⟨ha,t⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨ha,by omega⟩
  intro Y dy
  let S := P.filter fun p => n-p ∈ A
  have paid : (∑ p ∈ S, 1/(p:ℝ)) ≤ (2:ℝ)^26 := by
    apply le_trans _ cap
    let g := fun p => n-p
    have inj : Set.InjOn g (S : Set ℕ) := by
      intro a ha c hc e
      have := (data a (mem_filter.mp ha).1).2.2.1
      have := (data c (mem_filter.mp hc).1).2.2.1
      unfold g at e
      omega
    unfold weight
    apply sum_le_sum_of_injOn g inj
    · apply image_subset_iff.mpr
      intro p hp
      obtain ⟨r,u⟩ := mem_filter.mp hp
      have := data p r
      exact mem_filter.mpr ⟨u,by unfold g; omega⟩
    · intro p hp
      have := (data p (mem_filter.mp hp).1).2.2.1
      rw [show n-g p = p by unfold g; omega]
    · intros; positivity
  have sub : P \ S ⊆ hard n 0 Y A := by
    intro p hp
    obtain ⟨r,u⟩ := mem_sdiff.mp hp
    obtain ⟨pr,_,pd,miss⟩ := data p r
    have pl := lp p r
    simp only [hard,residual,outside,mem_filter,zero_add]
    refine ⟨⟨mem_filter.mpr ⟨mem_Icc.mpr (by omega),pr,by simpa using miss⟩,
      fun e => u (mem_filter.mpr ⟨r,e⟩),?_⟩,?_⟩
    · intro q hq near
      have pq : q.Prime := by
        rcases mem_insert.mp hq with e | z
        · subst q; decide
        · exact (mem_filter.mp z).2.1
      obtain ⟨m,hm,d,j,hj,t⟩ := near
      have mn : m ≤ n := by
        rcases mem_insert.mp hm with e | z
        · omega
        · exact (mem_Ico.mp (G.1.1 z)).2.le
      have jh : 1 ≤ j ∧ j ≤ 6 := mem_Icc.mp hj
      have qpos := pq.pos
      have pos : 0 < 2*j*q := by
        have : 0 < j := by omega
        positivity
      have eq : m-(n-p) = 2*j*q := by omega
      have a : q ∣ m-(n-p) := by rw [eq]; exact dvd_mul_left _ _
      have c := Nat.dvd_sub d a
      rw [show m-(m-(n-p)) = n-p by omega] at c
      have z := (far p r m hm (by omega) q pq d c).2
      have := Nat.mul_le_mul_right q (show 2*j ≤ 12 by omega)
      omega
    · rintro ⟨m,hm,lt,q,hq,d,c⟩
      have l := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) (Nat.dvd_sub (Nat.mem_primeFactors.mp hq).2.1 d)
      have mq : m ≤ n := by
        rcases mem_insert.mp hm with e | z
        · omega
        · exact (mem_Ico.mp (G.1.1 z)).2.le
      exact below_horizon (D := D) hq (by omega) (by omega) c
  have a := sum_sdiff (f := fun p : ℕ => 1/(p:ℝ)) (show S ⊆ P from filter_subset _ _)
  have t := sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => 1/(p:ℝ)) sub
    (by intros; positivity)
  simp only [mass,zero_add]
  linarith

end Erdos460.HeightCharge
#print axioms Erdos460.HeightCharge.below_horizon
#print axioms Erdos460.HeightCharge.hard_intervals
