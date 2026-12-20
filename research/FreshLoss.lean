/-
Copyright 2026 Sven Hardy Benson
SPDX-License-Identifier: MIT
-/
import EndpointDrift
import RoughTail460

open Finset
namespace Erdos460.Quotient
open ProblemSpec
noncomputable section
open scoped Classical


/-- Distinct actual loss primes above B in the window ending at n. -/
def fresh (n B W : ℕ) := (Ioc B W).filter fun p =>
  ∃ m : ℕ, m+p ≤ n ∧ n-m ≤ W ∧ B.factorial ∣ m-1 ∧ p ∈ deaths (m+p)

def pressure (n B W : ℕ) : ℝ := ∑ p ∈ fresh n B W, 1/(p:ℝ)
def budget (D L : ℕ) : ℝ := ∑ j ∈ Icc 1 L, 1/((j:ℝ)*D)

private theorem charge {D L p : ℕ} (hd : 0 < D) (hp : 0 < p)
    (S : Finset ℕ) (sub : S ⊆ Icc 1 L)
    (sep : ∀ i ∈ S, ∀ j ∈ S, i ≤ j → p ∣ j-i)
    (first : ∀ i ∈ S, p ≤ 2*(i*D)) :
    (∑ i ∈ S, 1/((i:ℝ)*D)) ≤ (2 + budget D L) * (1/(p:ℝ)) := by
  let f := fun q : ℕ => if q = 0 then (2:ℝ) else 1/((q:ℝ)*D)
  have block : ∀ i ∈ S, ∀ j ∈ S, i ≤ j → i/p = j/p → i = j := by
    intro i hi j hj ij eq
    have a := Nat.div_add_mod i p
    have b := Nat.div_add_mod j p
    rw [eq] at a
    have c := Nat.mod_lt j hp
    by_contra ne
    have := Nat.le_of_dvd (by omega : 0 < j-i) (sep i hi j hj ij)
    omega
  have inj : Set.InjOn (fun i => i/p) ↑S := by
    intro i hi j hj eq
    rcases le_total i j with h | h
    · exact block i hi j hj h eq
    · exact (block j hj i hi h eq.symm).symm
  have inc : S.image (fun i => i/p) ⊆ insert 0 (Icc 1 L) := by
    intro q h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    have := (mem_Icc.mp (sub hi)).2
    by_cases z : i/p = 0
    · exact mem_insert.mpr (Or.inl z)
    · exact mem_insert.mpr (Or.inr (mem_Icc.mpr
        ⟨Nat.one_le_iff_ne_zero.mpr z,(Nat.div_le_self i p).trans this⟩))
  have bd := sum_le_sum_of_subset_of_nonneg (f := f) inc
    (fun i _ _ => by unfold f; split <;> positivity)
  rw [sum_image inj,sum_insert (by simp),show f 0 = 2 by simp [f]] at bd
  have fe : ∑ i ∈ Icc 1 L, f i = budget D L := by
    apply sum_congr rfl
    intro i hi
    have := (mem_Icc.mp hi).1
    simp [f,show i ≠ 0 by omega]
  rw [fe] at bd
  refine le_trans ?_ (mul_le_mul_of_nonneg_right bd (by positivity : (0:ℝ) ≤ 1/(p:ℝ)))
  rw [sum_mul]
  apply sum_le_sum
  intro i hi
  have ip : 0 < i := (mem_Icc.mp (sub hi)).1
  change 1/((i:ℝ)*D) ≤ f (i/p) * _
  unfold f
  split
  · rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact_mod_cast first i hi
  · rw [div_mul_div_comm,one_mul]
    apply one_div_le_one_div_of_le (by positivity)
    have h := Nat.div_mul_le_self i p
    have k : i/p*D*p ≤ i*D := by
      rw [Nat.mul_right_comm]
      exact Nat.mul_le_mul_right D h
    exact_mod_cast k

/-- No contribution from primes through B. Repetitions of each larger
prime are paid for by a single reciprocal, with a first-hit correction. -/
theorem fresh_bound {n B L : ℕ} (hb : 2 ≤ B)
    (hn : (L+1)*B.factorial < n) :
    budget B.factorial L ≤ 2 * forcedWeight n +
      (2 + budget B.factorial L) * pressure n B ((L+1)*B.factorial) := by
  let D := B.factorial
  have hd : 0 < D := Nat.factorial_pos _
  let W := (L+1)*D
  let r := (n-1)%D
  have hr : r < D := Nat.mod_lt _ hd
  let m := fun j : ℕ => n-(r+j*D)
  let I := Icc 1 L
  let w := fun j : ℕ => 1/((j:ℝ)*D)
  have bounds : ∀ j ∈ I, 1 ≤ m j ∧ m j < n ∧ n-m j = r+j*D ∧
      n-m j ≤ W ∧ n-m j ≤ 2*(j*D) := by
    intro j hj
    obtain ⟨lo,hi⟩ := mem_Icc.mp hj
    have a := Nat.mul_le_mul_right D lo
    have b := Nat.mul_le_mul_right D hi
    rw [one_mul] at a
    change W < n at hn
    have eq : W = L*D+D := by simp [W,add_mul]
    unfold m
    omega
  have clean : ∀ j ∈ I, ∀ p : ℕ, p.Prime → p ∣ m j → ¬ p ∣ D := by
    intro j hj p hp d pd
    have h := bounds j hj
    have eq : m j + j*D = D*((n-1)/D)+1 := by
      have a := Nat.mod_add_div (n-1) D
      change r + D*((n-1)/D) = n-1 at a
      omega
    have b := dvd_add d (dvd_mul_of_dvd_right pd j)
    rw [eq] at b
    have c := Nat.dvd_sub b (dvd_mul_of_dvd_left pd ((n-1)/D))
    rw [Nat.add_sub_cancel_left] at c
    exact hp.not_dvd_one c
  let A := I.filter fun j => m j ∈ roughSet n
  have good : (∑ j ∈ A, w j) ≤ 2 * forcedWeight n := by
    have inj : Set.InjOn m ↑A := by
      intro i hi j hj eq
      have a := bounds i (mem_filter.mp hi).1
      have b := bounds j (mem_filter.mp hj).1
      exact Nat.eq_of_mul_eq_mul_right hd (by omega)
    have sub : A.image m ⊆ roughSet n := by
      intro x hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hj).2
    have bd := sum_le_sum_of_subset_of_nonneg (f := fun x => 1/((n-x:ℕ):ℝ)) sub
      (fun _ _ _ => by positivity)
    rw [sum_image inj] at bd
    refine le_trans ?_ (mul_le_mul_of_nonneg_left bd (by norm_num : (0:ℝ) ≤ 2))
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    have hi := (mem_filter.mp hj).1
    have h := bounds j hi
    have jp : 0 < j := (mem_Icc.mp hi).1
    have pos : 0 < n-m j := by omega
    unfold w
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact_mod_cast h.2.2.2.2

  let P := fresh n B W
  let hit := fun p j : ℕ => p ∣ m j ∧ p ≤ n-m j
  have cover : ∀ j ∈ I, m j ∉ roughSet n → ∃ p ∈ P, hit p j := by
    intro j hj bad
    obtain ⟨lo,lt,_,cap,_⟩ := bounds j hj
    have fail : ¬ Rough (m j) (n-m j) := fun h =>
      bad (mem_filter.mpr ⟨mem_Ico.mpr ⟨lo,lt⟩,h⟩)
    unfold Rough at fail
    push Not at fail
    obtain ⟨ne,q,hq,dq,lq⟩ := fail
    let p := (m j).minFac
    have hp : p.Prime := Nat.minFac_prime ne
    have d : p ∣ m j := Nat.minFac_dvd _
    have small : p ≤ q := Nat.minFac_le_of_dvd hq.two_le dq
    have large : B < p := by
      by_contra! le
      exact clean j hj p hp d (Nat.dvd_factorial hp.pos le)
    refine ⟨p,?_,d,by omega⟩
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨large,by omega⟩,m j,by omega,cap,?_,?_⟩
    · have a := Nat.mod_add_div (n-1) D
      change r + D*((n-1)/D) = n-1 at a
      have b := bounds j hj
      have eq : m j-1 = D*((n-1)/D)-j*D := by omega
      rw [eq]
      exact Nat.dvd_sub (dvd_mul_right _ _) (dvd_mul_left _ _)
    refine mem_filter.mpr ⟨mem_Ico.mpr (by constructor <;> omega),hp,
      dvd_add d (dvd_refl p),?_⟩
    rw [Nat.add_sub_cancel]
    refine mem_filter.mpr ⟨mem_Ico.mpr (by constructor <;> omega),Or.inr ?_⟩
    intro t ht dt
    have : p ≤ t := Nat.minFac_le_of_dvd ht.two_le dt
    omega
  have per : ∀ p ∈ P, (∑ j ∈ I.filter (hit p), w j) ≤
      (2 + budget D L) * (1/(p:ℝ)) := by
    intro p hp
    have pr : p.Prime := by
      obtain ⟨t,_,_,_,ht⟩ := (mem_filter.mp hp).2
      exact (mem_filter.mp ht).2.1
    apply charge hd pr.pos _ (filter_subset _ _)
    · intro i hi j hj le
      obtain ⟨ii,di,_⟩ := mem_filter.mp hi
      obtain ⟨jj,dj,_⟩ := mem_filter.mp hj
      have a := bounds i ii
      have b := bounds j jj
      have eq : m i - m j = (j-i)*D := by rw [Nat.sub_mul]; omega
      have d := Nat.dvd_sub di dj
      rw [eq] at d
      exact (pr.dvd_mul.mp d).resolve_right (clean i ii p pr di)
    · intro j hj
      obtain ⟨jj,_,le⟩ := mem_filter.mp hj
      exact le.trans (bounds j jj).2.2.2.2
  have pay := sum_le_sum per
  rw [← mul_sum] at pay
  refine le_trans ?_ (add_le_add good pay)
  unfold A
  simp only [sum_filter]
  rw [sum_comm, ← sum_add_distrib]
  change (∑ j ∈ I, w j) ≤ _
  apply sum_le_sum
  intro j hj
  have nn : ∀ p : ℕ, 0 ≤ (if hit p j then w j else 0) := by
    intro p
    unfold w; split <;> positivity
  split
  · exact le_add_of_nonneg_right (sum_nonneg fun p _ => nn p)
  · rename_i bad
    obtain ⟨p,hp,h⟩ := cover j hj bad
    rw [zero_add]
    exact le_trans (by simp [h])
      (single_le_sum (f := fun q => if hit q j then w j else 0) (fun q _ => nn q) hp)

/-- Simultaneous across all admissible cutoffs at this same endpoint. -/
theorem fresh_pressure {n B L : ℕ} {C ε : ℝ} (hb : 2 ≤ B)
    (hn : (L+1)*B.factorial < n) (low : forcedWeight n ≤ C)
    (scale : 2*C+2 ≤ ε*(2 + budget B.factorial L)) :
    1-ε ≤ pressure n B ((L+1)*B.factorial) := by
  have pos : 0 < 2 + budget B.factorial L := by
    unfold budget
    positivity
  apply le_of_mul_le_mul_left _ pos
  linarith only [fresh_bound hb hn,low,scale]

open Filter

theorem budget_large {D : ℕ} (hd : 0 < D) (C : ℝ) :
    ∃ L : ℕ, C ≤ budget D L := by
  have grow : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨L,hL⟩ := (grow.eventually (eventually_ge_atTop (C*D))).exists
  have b := log_add_one_le_harmonic L
  rw [harmonic_eq_sum_Icc,Rat.cast_sum] at b
  simp only [Rat.cast_inv,Rat.cast_natCast,Nat.cast_add,Nat.cast_one] at b
  refine ⟨L,?_⟩
  have eq : budget D L = (∑ i ∈ Icc 1 L, (i:ℝ)⁻¹) / D := by
    unfold budget
    rw [sum_div]
    apply sum_congr rfl
    intro i _
    rw [div_eq_mul_inv,one_mul,mul_inv_rev,div_eq_mul_inv,mul_comm]
  rw [eq,le_div_iff₀ (by positivity)]
  change C*D ≤ Real.log (L:ℝ) at hL
  by_cases h : L = 0
  · subst L
    simpa using hL
  · exact le_trans hL (le_trans (Real.log_le_log (by positivity)
      (by linarith : (L:ℝ) ≤ L+1)) b)

/-- Successive bands have disjoint prime supports. All windows end at n. -/
def Stack (n : ℕ) (ε : ℝ) : ℕ → ℕ → Prop
  | _, 0 => True
  | B, k+1 => ∃ W, B < W ∧ W < n ∧ 1-ε ≤ pressure n B W ∧ Stack n ε W k

theorem simultaneous_stack (C : ℝ) {ε : ℝ} (he : 0 < ε) (k : ℕ) :
    ∀ B : ℕ, 2 ≤ B → ∃ N : ℕ, ∀ n ≥ N, forcedWeight n ≤ C → Stack n ε B k := by
  induction k with
  | zero => exact fun _ _ => ⟨0,fun _ _ _ => trivial⟩
  | succ k ih =>
    intro B hb
    obtain ⟨L,hL⟩ := budget_large (Nat.factorial_pos B) ((2*C+2)/ε + 1)
    let W := (L+1)*B.factorial
    have hd : B ≤ B.factorial :=
      Nat.le_of_dvd (Nat.factorial_pos _) (Nat.dvd_factorial (by omega) le_rfl)
    by_cases neg : C < 0
    · refine ⟨0,?_⟩
      intro n _ low
      have nn : 0 ≤ forcedWeight n := by
        unfold forcedWeight weight
        exact sum_nonneg fun _ _ => by positivity
      exact False.elim (by linarith)
    have sc : (2*C+2)/ε ≤ budget B.factorial L := by linarith
    have pos : 0 < L := by
      by_contra! z
      have l : L = 0 := by omega
      rw [l] at sc
      rw [show budget B.factorial 0 = 0 by simp [budget]] at sc
      have t : 0 < (2*C+2)/ε := div_pos (by linarith) he
      linarith
    have lt : B < W := by
      unfold W
      rw [add_mul,one_mul]
      have : 0 < L*B.factorial := Nat.mul_pos pos (Nat.factorial_pos _)
      omega
    obtain ⟨N,hN⟩ := ih W (by omega)
    refine ⟨N+W+1,?_⟩
    intro n hn low
    have scale : 2*C+2 ≤ ε*(2+budget B.factorial L) := by
      linarith only [(div_le_iff₀ he).mp sc,he]
    exact ⟨W,lt,by omega,fresh_pressure (L := L) hb (by change W < n; omega) low scale,
      hN n (by omega) low⟩

/-- Failure requires both kinds of saturation on the very same integers.
The mass bound is uniform in the requested depth, cutoff and tolerance. -/
theorem failure_iff_stacks :
    ¬ RoughDiverges true ↔ ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ∀ k B : ℕ, 2 ≤ B →
      ∀ K : ℕ, ∃ n ≥ K, n % 2 = 0 ∧ Saturated ε n ∧ Stack n ε B k ∧
        forcedWeight n ≤ C := by
  constructor
  · intro fail
    have base : ∃ C : ℝ, ∀ K : ℕ, ∃ n ≥ K, forcedWeight n ≤ C := by
      by_contra! h
      apply fail
      intro C
      obtain ⟨K,hK⟩ := h C
      exact ⟨K,fun n hn _ _ => hK n hn⟩
    obtain ⟨C,hC⟩ := base
    have nn : 0 ≤ C := by
      obtain ⟨n,_,hn⟩ := hC 0
      refine le_trans ?_ hn
      unfold forcedWeight weight
      exact sum_nonneg fun _ _ => by positivity
    refine ⟨2*C+1,?_⟩
    intro ε he k B hb K
    obtain ⟨N,hN⟩ := simultaneous_stack (2*C+1) he k B hb
    obtain ⟨J,hJ⟩ := exists_nat_gt ((2*C+1)/ε)
    have big := (div_lt_iff₀ he).mp hJ
    by_contra bad
    have drift : ∀ j : ℕ, j ≤ J → ∃ M : ℕ, ∀ n ≥ M, n % 2 = 0 →
        min (2*C+1) ((j:ℝ)*ε) ≤ forcedWeight n := by
      intro j
      induction j with
      | zero =>
        intro _
        refine ⟨0,?_⟩
        intro n _ _
        refine le_trans (min_le_right _ _) ?_
        simp only [Nat.cast_zero,zero_mul]
        unfold forcedWeight weight
        exact sum_nonneg fun _ _ => by positivity
      | succ j ih =>
        intro hj
        obtain ⟨M,hM⟩ := ih (by omega)
        refine ⟨K+N+20+2*M,?_⟩
        intro n hn e
        by_cases low : forcedWeight n ≤ 2*C+1
        · have ns : ¬ Saturated ε n := fun sat =>
            bad ⟨n,by omega,e,sat,hN n (by omega) low,low⟩
          unfold Saturated at ns
          push Not at ns
          obtain ⟨i,hi,deficit⟩ := ns
          have prev := hM (n-2*i) (by omega) (by omega)
          have step := cumulative (k := i) e (by omega)
          rw [Nat.cast_succ]
          rcases le_total (2*C+1) ((j:ℝ)*ε) with left | right
          · rw [min_eq_left left] at prev
            exact le_trans (min_le_left _ _) (by linarith only [prev,step,deficit,he])
          · rw [min_eq_right right] at prev
            exact le_trans (min_le_right _ _) (by linarith only [prev,step,deficit])
        · exact le_trans (min_le_left _ _) (le_of_not_ge low)
    obtain ⟨M,hM⟩ := drift J le_rfl
    obtain ⟨n,hn,low⟩ := hC (M+1)
    have high : ∀ t ≥ M, t % 2 = 0 → 2*C+1 ≤ forcedWeight t := by
      intro t ht e
      simpa only [min_eq_left big.le] using hM t ht e
    by_cases e : n % 2 = 0
    · linarith only [high n (by omega) e,low,nn]
    · have step := odd_transfer (by omega : (n-1) % 2 = 0)
      rw [show n-1+1 = n by omega] at step
      linarith only [high (n-1) (by omega) (by omega),step,low]
  · rintro ⟨C,hC⟩ h
    obtain ⟨K,hK⟩ := h C
    obtain ⟨n,hn,_,_,_,low⟩ := hC 1 one_pos 0 2 le_rfl K
    obtain ⟨A,hA⟩ := greedy_exists true n
    exact (hK n hn A hA).not_ge low

end
end Erdos460.Quotient
#print axioms Erdos460.Quotient.fresh_bound
#print axioms Erdos460.Quotient.fresh_pressure
#print axioms Erdos460.Quotient.budget_large
#print axioms Erdos460.Quotient.simultaneous_stack
#print axioms Erdos460.Quotient.failure_iff_stacks
