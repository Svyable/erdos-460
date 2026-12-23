import research.ExpiryWindow

open Finset
namespace Erdos460.SupplyBlocks
open ProblemSpec PrefixNeighbors

/-- Count endpoints in (M,M+X] accepting offset d by roughness alone. -/
noncomputable def hits (M X d : ℕ) : Finset ℕ :=
  open Classical in (Ioc M (M+X)).filter fun n => Rough (n-d) d

/-- Uniform in the starting point. Discharged by the translated beta sieve. -/
def Estimate : Prop :=
  ∃ (c : ℝ) (U Y : ℕ), 0 < c ∧ ∀ M X d : ℕ, Y ≤ d → d ≤ M → d^U ≤ X →
    c * X / Real.log d ≤ ((hits M X d).card : ℝ)

noncomputable def w (d : ℕ) : ℝ := 1 / ((d:ℝ) * Real.log d)

private theorem shell {a : ℕ} (ha : 4 ≤ a) :
    1 / 4 ≤ ∑ d ∈ Ioc a (a^4), w d := by
  have ap : 0 < (a:ℝ) := by positivity
  have l : 1 ≤ Real.log a := by
    have e := Real.log_le_log (by norm_num : (0:ℝ) < 2^2)
      (show (2:ℝ)^2 ≤ a by norm_num; exact_mod_cast ha)
    rw [Real.log_pow] at e
    norm_num at e
    linarith [Real.log_two_gt_d9]
  have aa : a ≤ a^4 := Nat.le_self_pow (by decide) _
  have hs : Real.log a ≤ ∑ d ∈ Ioc a (a^4), (1:ℝ)/d := by
    have eq : (harmonic (a^4):ℝ) = harmonic a + ∑ d ∈ Ioc a (a^4), (1:ℝ)/d := by
      have split : Icc 1 (a^4) = Icc 1 a ∪ Ioc a (a^4) := by
        ext d
        simp only [mem_union,mem_Icc,mem_Ioc]
        omega
      have dis : Disjoint (Icc 1 a) (Ioc a (a^4)) := by
        rw [disjoint_left]
        intro d u v
        exact (not_lt_of_ge (mem_Icc.mp u).2) (mem_Ioc.mp v).1
      simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div]
      rw [split,sum_union dis]
    have lo := (Real.log_le_log (by positivity : 0 < ((a^4:ℕ):ℝ))
      (by exact_mod_cast Nat.le_succ (a^4))).trans (log_add_one_le_harmonic (a^4))
    rw [Nat.cast_pow,Real.log_pow] at lo
    norm_num at lo
    linarith only [lo,eq,harmonic_le_one_add_log a,l]
  apply le_of_mul_le_mul_left _ (show 0 < 4 * Real.log a by linarith)
  rw [mul_sum,show 4 * Real.log a * (1/4) = Real.log a by ring]
  apply hs.trans
  apply sum_le_sum
  intro d hd
  obtain ⟨ad,da⟩ := mem_Ioc.mp hd
  have dp : (1:ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have lp := Real.log_pos dp
  have ld := Real.log_le_log (by linarith : (0:ℝ) < d) (by exact_mod_cast da : (d:ℝ) ≤ ((a^4:ℕ):ℝ))
  rw [Nat.cast_pow,Real.log_pow] at ld
  norm_num at ld
  unfold w
  rw [mul_one_div]
  have pd : 0 < (d:ℝ) := by linarith
  field_simp
  linarith

private theorem stack {a : ℕ} (ha : 4 ≤ a) (k : ℕ) :
    (k:ℝ)/4 ≤ ∑ d ∈ Ioc a (a^(4^k)), w d := by
  induction k with
  | zero => simp
  | succ k ih =>
    let b := a^(4^k)
    have ab : a ≤ b := Nat.le_self_pow (by positivity) _
    have bb : b ≤ b^4 := Nat.le_self_pow (by decide) _
    rw [pow_succ 4 k,pow_mul,← sum_Ioc_consecutive w ab bb]
    push_cast
    change _ ≤ (∑ d ∈ Ioc a b, w d) + ∑ d ∈ Ioc b (b^4), w d
    linarith only [ih,shell (ha.trans ab)]

/-- One common set of distinct marks for an entire run, with all ages
strictly greater than H. The last endpoint has the smallest weight. -/
def Run (C : ℝ) (M H n : ℕ) : Prop :=
  ∃ S : Finset ℕ, C < weight n S ∧
    ∀ s ≤ H, ∀ m ∈ S, M < m ∧ H < n-s-m ∧ m ∈ roughSet (n-s)

theorem run_bounds {C : ℝ} {M H n : ℕ} (r : Run C M H n) (s : ℕ) (hs : s ≤ H) :
    C < forcedWeight (n-s) ∧ ∀ b A, Greedy b (n-s) A → C < weight (n-s) (keep (n-s) A) := by
  obtain ⟨S,big,v⟩ := r
  have g : C < forcedWeight (n-s) := by
    apply big.trans_le
    apply le_trans (b := weight (n-s) S)
    · apply sum_le_sum
      intro m a
      have pos : 0 < n-s-m := lt_of_le_of_lt (Nat.zero_le _) (v s hs m a).2.1
      exact one_div_le_one_div_of_le (by exact_mod_cast pos)
        (by exact_mod_cast (show n-s-m ≤ n-m by omega))
    · apply sum_le_sum_of_subset_of_nonneg (show S ⊆ roughSet (n-s) from fun m a => (v s hs m a).2.2)
      intros; positivity
  refine ⟨g,fun b A G => g.trans_le ?_⟩
  apply sum_le_sum_of_subset_of_nonneg (ExpiryWindow.rough_kept G)
  intros; positivity

private theorem average {M X a B : ℕ} {c C : ℝ} (hx : 0 < X)
    (rows : ∀ d ∈ Ioc a B, c * X / Real.log d ≤ ((hits M X d).card:ℝ))
    (budget : C < c * ∑ d ∈ Ioc a B, w d) :
    ∃ n ∈ Ioc M (M+X), C < ∑ d ∈ (Ioc a B).filter (fun d => n ∈ hits M X d), 1/(d:ℝ) := by
  classical
  by_contra! no
  have low : C * X < ∑ d ∈ Ioc a B, ∑ n ∈ Ioc M (M+X),
      if n ∈ hits M X d then (1:ℝ)/d else 0 := by
    apply (mul_lt_mul_of_pos_right budget (by exact_mod_cast hx : (0:ℝ) < X)).trans_le
    rw [mul_sum,sum_mul]
    apply sum_le_sum
    intro d hd
    rw [← sum_filter]
    have eq : (Ioc M (M+X)).filter (fun n => n ∈ hits M X d) = hits M X d := by
      exact filter_mem_eq_of_subset (filter_subset _ _)
    rw [eq,sum_const,nsmul_eq_mul]
    apply le_trans _ (mul_le_mul_of_nonneg_right (rows d hd) (by positivity : (0:ℝ) ≤ 1/d))
    unfold w
    simp only [div_eq_mul_inv,mul_inv_rev]
    exact le_of_eq (by ring)
  rw [sum_comm] at low
  have top := sum_le_sum no
  simp_rw [sum_filter] at top
  rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.add_sub_cancel_left,mul_comm] at top
  exact (not_lt_of_ge top) low

theorem runs_of_estimate (est : Estimate) (C : ℝ) :
    ∃ K H₀ : ℕ, ∀ H ≥ H₀, ∀ M : ℕ, ∃ n : ℕ, M+H < n ∧ n ≤ M+H^K ∧ Run C M H n := by
  classical
  obtain ⟨c,U,Y,cp,rows⟩ := est
  obtain ⟨k,hk⟩ := exists_nat_gt (4*C/c)
  let E := 2 * 4^k
  refine ⟨E*(U+1)+1,Y+4,?_⟩
  intro H h M
  let a := H^2
  let B := a^(4^k)
  let X := B^(U+1)
  have ha : H ≤ a := Nat.le_self_pow (by decide) _
  have ab : a ≤ B := Nat.le_self_pow (by positivity) _
  have bx : B ≤ X := Nat.le_self_pow (by omega) _
  have xp : 0 < X := by omega
  have price : C < c * ∑ d ∈ Ioc a B, w d := by
    have := (div_lt_iff₀ cp).mp hk
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (stack (a := a) (by omega) k) cp.le)
    nlinarith
  have supply : ∀ d ∈ Ioc a B, c * X / Real.log d ≤ ((hits (M+B) X d).card:ℝ) := by
    intro d hd
    obtain ⟨ad,db⟩ := mem_Ioc.mp hd
    exact rows _ _ _ (by omega) (by omega) ((Nat.pow_le_pow_left db U).trans
      (Nat.pow_le_pow_right (by omega : 0 < B) (Nat.le_succ U)))
  obtain ⟨n,hn,rich⟩ := average xp supply price
  obtain ⟨lo,hi⟩ := mem_Ioc.mp hn
  have bound : n ≤ M+H^(E*(U+1)+1) := by
    have t : H^(E*(U+1)) = X := by unfold X B a E; rw [pow_mul,pow_mul]
    rw [pow_succ,t]
    have := Nat.mul_le_mul_left X (show 2 ≤ H by omega)
    omega
  let D := (Ioc a B).filter fun d => n ∈ hits (M+B) X d
  have spec : ∀ d ∈ D, 2*H < d ∧ d < n ∧ Rough (n-d) d := by
    intro d hd
    obtain ⟨u,v⟩ := mem_filter.mp hd
    obtain ⟨ad,db⟩ := mem_Ioc.mp u
    have t : 2*H ≤ a := by unfold a; nlinarith
    exact ⟨by omega,by omega,(mem_filter.mp v).2⟩
  let f := fun d => n-d
  have inj : Set.InjOn f (D : Set ℕ) := by
    intro i u j v eq
    have := (spec i u).2.1
    have := (spec j v).2.1
    unfold f at eq
    omega
  refine ⟨n,by omega,bound,D.image f,?_,?_⟩
  · unfold weight
    rw [sum_image inj]
    apply rich.trans_le
    apply sum_le_sum
    intro d hd
    have := (spec d hd).2.1
    rw [show n-f d=d by unfold f; omega]
  · intro s sh m hm
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hm
    obtain ⟨g,l,r⟩ := spec d hd
    have db := (mem_Ioc.mp (mem_filter.mp hd).1).2
    unfold f
    refine ⟨by omega,by omega,mem_filter.mpr ⟨mem_Ico.mpr (by omega),?_⟩⟩
    exact r.imp_right fun u p pr dv => lt_of_le_of_lt (by omega) (u p pr dv)

/-- A block of length 2H cannot replace the polynomial length uniformly
in the start. Any internal old mark in this block must equal M+1. -/
theorem short_block_failure (H K : ℕ) :
    ∃ M ≥ K, ∀ n ≤ M+2*H, ¬ Run 1 M H n := by
  classical
  let M := (H+K+1).factorial
  have high : H+K+1 ≤ M := Nat.self_le_factorial _
  refine ⟨M,by omega,?_⟩
  intro n hn r
  obtain ⟨S,big,ok⟩ := r
  have sub : S ⊆ {M+1} := by
    intro m a
    obtain ⟨u,v,w⟩ := ok 0 (Nat.zero_le _) m a
    rw [Nat.sub_zero] at v w
    apply mem_singleton.mpr
    by_contra ne
    obtain ⟨p,pr,d⟩ := Nat.exists_prime_and_dvd (show m-M ≠ 1 by omega)
    have l := Nat.le_of_dvd (show 0 < m-M by omega) d
    have dp : p ∣ M := Nat.dvd_factorial pr.pos (by omega)
    have pm := dvd_add d dp
    rw [Nat.sub_add_cancel u.le] at pm
    rcases (mem_filter.mp w).2 with e|t
    · omega
    · have := t p pr pm
      omega
  have cap : weight n S ≤ weight n {M+1} := by
    apply sum_le_sum_of_subset_of_nonneg sub
    intros; positivity
  have e := big.trans_le cap
  rw [weight,sum_singleton] at e
  by_cases z : n-(M+1) = 0
  · norm_num [z] at e
  · have one : (1:ℝ) ≤ ((n-(M+1):ℕ):ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr z
    have cap1 := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) one
    rw [div_one] at cap1
    exact (not_lt_of_ge cap1) e

end Erdos460.SupplyBlocks
#print axioms Erdos460.SupplyBlocks.run_bounds
#print axioms Erdos460.SupplyBlocks.runs_of_estimate
#print axioms Erdos460.SupplyBlocks.short_block_failure
