import research.ReturnSupply
open Finset Filter
namespace Erdos460.PowerWindow
open SixReturns

def Key (n s D p q : ℕ) : Prop :=
  q ∈ (n-(s+p)).primeFactors ∧
    (s+p < q ∨ ∃ k : ℕ, D < q^k ∧ q^k ∣ n-(s+p))

theorem separated {n s D p r q : ℕ} (hi : s+D < n) (pd : p ≤ D) (rd : r ≤ D)
    (a : ∃ k : ℕ, D < q^k ∧ q^k ∣ n-(s+p))
    (b : ∃ k : ℕ, D < q^k ∧ q^k ∣ n-(s+r)) : p = r := by
  obtain ⟨i,li,di⟩ := a
  obtain ⟨j,lj,dj⟩ := b
  let v := q^(min i j)
  have l : D < v := by
    unfold v
    rcases le_total i j with h | h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h]
  have u : v ∣ n-(s+p) := dvd_trans (pow_dvd_pow q (min_le_left i j)) di
  have w : v ∣ n-(s+r) := dvd_trans (pow_dvd_pow q (min_le_right i j)) dj
  rcases lt_trichotomy p r with e | e | e
  · have := Nat.le_of_dvd (by omega : 0 < n-(s+p)-(n-(s+r))) (Nat.dvd_sub u w)
    omega
  · exact e
  · have := Nat.le_of_dvd (by omega : 0 < n-(s+r)-(n-(s+p))) (Nat.dvd_sub w u)
    omega

private theorem column {n s D q : ℕ} {P : Finset ℕ} (hi : s+D < n) (hq : 0 < q)
    (h : ∀ p ∈ P, p ≤ D ∧ q ≤ s+p ∧ q ∣ n-(s+p)) :
    mass s P ≤ (harmonic (s+D) : ℝ) / q := by
  let f := fun p => (s+p)/q
  have map : ∀ p ∈ P, f p ∈ Icc 1 (s+D) := by
    intro p hp
    obtain ⟨a,b,_⟩ := h p hp
    exact mem_Icc.mpr ⟨Nat.div_pos b hq,(Nat.div_le_self _ _).trans (by omega)⟩
  have eq : ∀ p ∈ P, s+p = n%q + q*f p := by
    intro p hp
    obtain ⟨a,_,d⟩ := h p hp
    have e : (s+p)%q = n%q := (Nat.modEq_iff_dvd' (by omega : s+p ≤ n)).mpr d
    unfold f
    rw [← e,Nat.mod_add_div]
  have inj : Set.InjOn f (P : Set ℕ) := by
    intro p hp r hr e
    have a := eq p hp
    rw [e,← eq r hr] at a
    omega
  rw [harmonic_eq_sum_Icc,Rat.cast_sum,sum_div,mass]
  apply sum_le_sum_of_injOn f inj (image_subset_iff.mpr map)
  · intro p hp
    have pos : 0 < f p := (mem_Icc.mp (map p hp)).1
    rw [Rat.cast_inv,Rat.cast_natCast,← one_div,div_div]
    have u : f p*q ≤ s+p := by rw [mul_comm]; have := eq p hp; omega
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast u)
  · intro i _ _
    rw [Rat.cast_inv,Rat.cast_natCast]
    positivity

theorem low {n s D : ℕ} {P : Finset ℕ} (lo : 2 ≤ D) (hi : s+D < n)
    (big : Real.log D * (harmonic (s+D) : ℝ)^2 ≤ Real.log (n-(s+D):ℕ))
    (np : 1 < n-(s+D))
    (h : ∀ p ∈ P, p ≤ D ∧ ∀ q, ¬ Key n s D p q) :
    mass s P ≤ 1 := by
  classical
  let F := fun p : ℕ => (n-(s+p)).primeFactors
  have small : ∀ p ∈ P, ∀ q ∈ F p, q ≤ s+p ∧ q^(n-(s+p)).factorization q ≤ D := by
    intro p hp q hq
    have z := (h p hp).2 q
    exact ⟨le_of_not_gt (fun t => z ⟨hq,.inl t⟩),
      le_of_not_gt (fun t => z ⟨hq,.inr ⟨_,t,Nat.ordProj_dvd _ _⟩⟩)⟩
  have into : ∀ p ∈ P, F p ⊆ Icc 1 (s+D) := by
    intro p hp q hq
    have := (h p hp).1
    have := (small p hp q hq).1
    exact mem_Icc.mpr ⟨(Nat.mem_primeFactors.mp hq).1.one_le,by omega⟩
  let w := fun p : ℕ => (1:ℝ)/((s+p:ℕ):ℝ)
  have bill : (∑ p ∈ P, ((F p).card:ℝ) * w p) ≤ (harmonic (s+D) : ℝ)^2 := by
    calc
      _ = ∑ p ∈ P, ∑ q ∈ Icc 1 (s+D), if q ∈ F p then w p else 0 := by
        apply sum_congr rfl
        intro p hp
        have e : (Icc 1 (s+D)).filter (· ∈ F p) = F p := by
          ext q
          rw [mem_filter]
          exact ⟨And.right, fun a => ⟨into p hp a,a⟩⟩
        rw [← sum_filter,e,sum_const,nsmul_eq_mul]
      _ ≤ ∑ q ∈ Icc 1 (s+D), (harmonic (s+D):ℝ)/q := by
        rw [sum_comm]
        apply sum_le_sum
        intro q hq
        rw [← sum_filter]
        apply column hi (mem_Icc.mp hq).1
        intro p hp
        obtain ⟨u,v⟩ := mem_filter.mp hp
        exact ⟨(h p u).1,(small p u q v).1,(Nat.mem_primeFactors.mp v).2.1⟩
      _ = _ := by
        rw [sq,harmonic_eq_sum_Icc,Rat.cast_sum,mul_sum]
        apply sum_congr rfl
        intro q _
        rw [Rat.cast_inv,Rat.cast_natCast,div_eq_mul_inv]
  have ld : 0 ≤ Real.log D := Real.log_nonneg (by exact_mod_cast (show 1 ≤ D by omega))
  apply le_of_mul_le_mul_left _ (Real.log_pos (by exact_mod_cast np : (1:ℝ)<(n-(s+D):ℕ)))
  rw [mul_one]
  apply le_trans _ ((mul_le_mul_of_nonneg_left bill ld).trans big)
  rw [mass,mul_sum,mul_sum]
  apply sum_le_sum
  intro p hp
  have := (h p hp).1
  have b : n-(s+D) ≤ D^(F p).card := by
    calc
      _ ≤ n-(s+p) := by omega
      _ = ∏ q ∈ F p, q ^ (n-(s+p)).factorization q :=
        Nat.prod_primeFactors_pow_factorization (by omega)
      _ ≤ ∏ _q ∈ F p, D := prod_le_prod (fun q hq => (small p hp q hq).2)
      _ = _ := by simp
  have u := Real.log_le_log (by exact_mod_cast (show 0 < n-(s+D) by omega) :
    (0:ℝ) < (n-(s+D):ℕ)) (by exact_mod_cast b :
      ((n-(s+D):ℕ):ℝ) ≤ (D:ℝ)^(F p).card)
  rw [Real.log_pow,mul_comm] at u
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right u (by positivity)

theorem height_eventually (a : ℕ) (ha : 0 < a) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ s : ℕ, s ≤ 1 →
      let D := (Nat.log 2 n)^a
      1 < n-(s+D) ∧ Real.log D * (harmonic (s+D) : ℝ)^2 ≤ Real.log (n-(s+D):ℕ) := by
  let c := ((a:ℝ)+2)^3
  have cp : 0 < c := by unfold c; positivity
  have lim := (isLittleO_log_rpow_rpow_atTop 3 (by norm_num : (0:ℝ)<1)).bound
    (by positivity : (0:ℝ) < 1/(4*c))
  obtain ⟨X,hX⟩ := eventually_atTop.1 lim
  obtain ⟨k,hk⟩ := exists_nat_gt X
  have ev := (tendsto_pow_const_div_const_pow_of_one_lt a (by norm_num : (1:ℝ) < 2)).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))
  obtain ⟨K,hK⟩ := eventually_atTop.1 ev
  refine ⟨2^(k+K+4),?_⟩
  intro n hn s hs
  let L := Nat.log 2 n
  let D := L^a
  have hl : k+K+4 ≤ L := Nat.le_log_of_pow_le (by decide) hn
  have lp : (4:ℝ) ≤ L := by exact_mod_cast (show 4 ≤ L by omega)
  have lg : 1 ≤ Real.log L := (Real.le_log_iff_exp_le (by linarith)).mpr
    (by linarith [Real.exp_one_lt_d9])
  have ld : L ≤ D := Nat.le_self_pow ha.ne' _
  have ln : 2^L ≤ n := Nat.pow_log_le_self 2 (by have : 0 < n := lt_of_lt_of_le (by positivity) hn; omega)
  have dn : 4*D < 2^L := by
    have t : (L:ℝ)^a / 2^L < 1/4 := hK L (by omega)
    have u := (div_lt_div_iff₀ (by positivity) (by norm_num)).mp t
    rw [one_mul,mul_comm] at u
    exact_mod_cast u
  refine ⟨by change 1 < n-(s+D); omega,?_⟩
  have l : (L:ℝ)/4 ≤ Real.log (n-(s+D):ℕ) := by
    have u : 2^L ≤ 2*(n-(s+D)) := by omega
    have r := Real.log_le_log (by positivity : (0:ℝ) < 2^L)
      (by exact_mod_cast u : (2:ℝ)^L ≤ 2*((n-(s+D):ℕ):ℝ))
    rw [Real.log_pow,Real.log_mul (by norm_num) (by exact_mod_cast
      (show n-(s+D) ≠ 0 by omega))] at r
    nlinarith [Real.log_two_gt_d9,Real.log_two_lt_d9]
  have y := hX L (hk.le.trans (by exact_mod_cast (show k ≤ L by omega)))
  change ‖Real.log L ^ (3:ℝ)‖ ≤ 1/(4*c) * ‖(L:ℝ) ^ (1:ℝ)‖ at y
  rw [Real.rpow_one,show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by exact pow_nonneg (by linarith : 0 ≤ Real.log L) 3),
    abs_of_nonneg (by positivity),← mul_div_right_comm,one_mul,div_le_iff₀ (by positivity)] at y
  have z : Real.log D = a*Real.log L := by unfold D; rw [Nat.cast_pow,Real.log_pow]
  have u : Real.log (s+D:ℕ) ≤ Real.log 2 + Real.log D := by
    rw [← Real.log_mul (by norm_num) (by exact_mod_cast (show D ≠ 0 by omega))]
    exact Real.log_le_log (by exact_mod_cast (show 0 < s+D by omega))
      (by exact_mod_cast (show s+D ≤ 2*D by omega))
  have hn0 : 0 ≤ (harmonic (s+D):ℝ) := by
    rw [harmonic_eq_sum_Icc,Rat.cast_sum]
    apply sum_nonneg
    intro i _
    rw [Rat.cast_inv,Rat.cast_natCast]
    positivity
  let b := ((a:ℝ)+2) * Real.log L
  have hm : (harmonic (s+D):ℝ) ≤ b := by
    unfold b
    linarith [harmonic_le_one_add_log (s+D), Real.log_two_lt_d9]
  have lab : Real.log D ≤ b := by unfold b; linarith
  calc
    _ ≤ b * b^2 := mul_le_mul lab (pow_le_pow_left₀ hn0 hm 2) (sq_nonneg _) (hn0.trans hm)
    _ = c * Real.log L ^ 3 := by unfold c b; ring
    _ ≤ (L:ℝ)/4 := by linarith
    _ ≤ _ := l

end Erdos460.PowerWindow
#print axioms Erdos460.PowerWindow.separated
#print axioms Erdos460.PowerWindow.low
#print axioms Erdos460.PowerWindow.height_eventually
