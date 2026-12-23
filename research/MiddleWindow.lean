import research.FutureDelay
open Finset
namespace Erdos460.PowerWindow
open SixReturns HeightCharge

def tower (k : ℕ) : ℕ := 2^(2^k)
def level (n : ℕ) : ℕ := Nat.log 2 (Nat.log 2 n) / 1600

private theorem grows (k : ℕ) (h : 20 ≤ k) : 1600*(k+1) ≤ 2^k := by
  induction k, h using Nat.le_induction with
  | base => decide
  | succ k h ih => rw [pow_succ]; omega

theorem window {n k s : ℕ} (e : k = level n) (hk : 20 ≤ k) (hs : s ≤ 1) :
    let D := tower (400*k)
    Nat.log 2 n ≤ tower k ∧ 4 ≤ Nat.log 2 n ∧ 3 ≤ D ∧ 1 < n-(s+D) ∧
    Real.log D * (harmonic (s+D) : ℝ)^2 ≤ Real.log (n-(s+D):ℕ) := by
  let L := Nat.log 2 n
  let t := 2^(400*k)
  let D := 2^t
  change k = Nat.log 2 L / 1600 at e
  have ll : 2^(1600*k) ≤ L := by
    have ne : L ≠ 0 := by
      intro h
      rw [h] at e
      simp at e
      omega
    exact (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 1600*k ≤ Nat.log 2 L by omega)).trans (Nat.pow_log_le_self 2 ne)
  have ly : L ≤ tower k := by
    apply (Nat.lt_pow_succ_log_self (by decide : 1 < 2) L).le.trans
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (by have := grows k hk; omega)
  have tl : 4 ≤ t := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ 400*k by omega)
  have t4 : t^4 ≤ L := by
    unfold t
    rw [← pow_mul,show 400*k*4=1600*k by omega]
    exact ll
  have t3 : 4*t^3 ≤ L := by nlinarith only [t4,mul_le_mul_of_nonneg_right tl (Nat.zero_le (t^3))]
  have tL : t+2 ≤ L := by
    have a : t ≤ t^3 := Nat.le_self_pow (by decide) _
    omega
  have dl : 4 ≤ D := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ t by omega)
  have np : 0 < n := by
    by_contra! h
    have : L = 0 := by simp [L,show n=0 by omega]
    omega
  have dn : 4*D ≤ n := by
    apply le_trans _ (Nat.pow_log_le_self 2 np.ne')
    have a := Nat.pow_le_pow_right (by decide : 0 < 2) tL
    rw [pow_add] at a
    change 4*D ≤ 2^L
    unfold D
    omega
  change L ≤ tower k ∧ 4 ≤ L ∧ 3 ≤ D ∧ 1 < n-(s+D) ∧ _
  refine ⟨ly,by omega,by omega,by omega,?_⟩
  have bot : (L:ℝ)/4 ≤ Real.log (n-(s+D):ℕ) := by
    have u : 2^L ≤ 2*(n-(s+D)) := (Nat.pow_log_le_self 2 np.ne').trans (by omega)
    have r := Real.log_le_log (by positivity : (0:ℝ) < 2^L)
      (by exact_mod_cast u : (2:ℝ)^L ≤ 2*((n-(s+D):ℕ):ℝ))
    rw [Real.log_pow,Real.log_mul (by norm_num) (by exact_mod_cast
      (show n-(s+D) ≠ 0 by omega))] at r
    have lp : (4:ℝ) ≤ L := by exact_mod_cast (show 4 ≤ L by omega)
    nlinarith [Real.log_two_gt_d9,Real.log_two_lt_d9]
  have top : Real.log D = t*Real.log 2 := by unfold D; push_cast; rw [Real.log_pow]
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
  have tp : (8:ℝ) ≤ t := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ 400*k by omega) : 8 ≤ t)
  have hm : (harmonic (s+D):ℝ) ≤ t := by
    nlinarith [harmonic_le_one_add_log (s+D),Real.log_two_lt_d9]
  have lab : Real.log D ≤ t := by nlinarith [Real.log_two_lt_d9]
  calc
    _ ≤ (t:ℝ) * t^2 := mul_le_mul lab (pow_le_pow_left₀ hn0 hm 2) (sq_nonneg _) (by positivity)
    _ ≤ (L:ℝ)/4 := by linarith [show (4:ℝ)*t^3 ≤ L by exact_mod_cast t3]
    _ ≤ _ := bot

private theorem log_tower (k : ℕ) :
    Real.log (Real.log (tower k)) = k * Real.log 2 + Real.log (Real.log 2) := by
  unfold tower
  push_cast
  rw [Real.log_pow,Real.log_mul (by positivity) (Real.log_pos (by norm_num)).ne']
  push_cast
  rw [Real.log_pow]

theorem supply_window (C : ℝ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ s ≤ 1,
      let k := level n
      let D := tower (400*k)
      let Y := tower (k+2)
      20 ≤ k ∧ C + 100 * mass 0 (ps Y) < mass 0 (sources n s D) := by
  obtain ⟨B,hB⟩ := prime_bound
  obtain ⟨r,hr⟩ := exists_nat_gt (C + 102*B + 100*Real.log (Real.log 2) + 300)
  refine ⟨2^(2^(1600*(r+20))),?_⟩
  intro n hn s hs
  let k := level n
  let D := tower (400*k)
  let Y := tower (k+2)
  let L := Nat.log 2 n
  have h1 : 2^(1600*(r+20)) ≤ L := Nat.le_log_of_pow_le (by decide) hn
  have h2 : 1600*(r+20) ≤ Nat.log 2 L := Nat.le_log_of_pow_le (by decide) h1
  have rk : r+20 ≤ k := by change r+20 ≤ Nat.log 2 L / 1600; omega
  have hk : 20 ≤ k := by omega
  obtain ⟨ly,hl,hd,np,_⟩ := window (n := n) (k := k) rfl hk hs
  have yy : tower k ≤ Y := Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k ≤ k+2))
  have l : L ≤ Y := ly.trans yy
  have m : mass 0 (ps L) ≤ mass 0 (ps Y) := by
    apply sum_le_sum_of_subset_of_nonneg _ (by intros; positivity)
    intro p hp
    obtain ⟨i,u⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp i).1,(mem_Ioc.mp i).2.trans l⟩,u⟩
  have b := supply (s := s) (D := D) (by omega : s < n)
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n) hl
  have small := (abs_le.mp (hB (tower (k+2)) (by omega))).2
  have big := (abs_le.mp (hB (tower (400*k)) (by omega))).1
  rw [log_tower] at small big
  push_cast at small big
  have lp : (r:ℝ)+20 ≤ k := by exact_mod_cast rk
  refine ⟨hk,?_⟩
  change C + 100 * mass 0 (ps Y) < mass 0 (sources n s D)
  change mass 0 (ps D) ≤ mass 0 (ps L) + 1 + mass 0 (sources n s D) at b
  unfold Y D at *
  nlinarith only [m,b,small,big,lp,hr,Real.log_two_lt_d9,Real.log_two_gt_d9,
    Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) k]

end Erdos460.PowerWindow
#print axioms Erdos460.PowerWindow.window
#print axioms Erdos460.PowerWindow.supply_window
