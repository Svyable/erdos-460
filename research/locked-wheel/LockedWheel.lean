import OwnerWheel
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option warningAsError true

namespace Erdos460.HalfRough

/-- Every prime outside the 2,3 wheel through A has already been
assigned to the first positive owner if the endpoint is locked. -/
def Locked (n A : ℕ) : Prop :=
  ∀ q, q.Prime → 3 < q → q ≤ A → q ∣ n-1

theorem locked_one_selected {n : ℕ} {B : ℕ → Prop}
    (hG : Greedy true n B) (hn : 1 < n) : B 1 := by
  apply (hG 1).mpr
  refine ⟨by omega, hn, ?_⟩
  intro b hb _
  have hb0 : b = 0 := by omega
  subst b
  rw [show n-0 = (n-1)+1 by omega]
  simp

/-- Actual greedy chronology forces every selected offset other than 1
in the locked prefix to have a 2,3-smooth predecessor. -/
theorem locked_selected_smooth {n A a q : ℕ} {B : ℕ → Prop}
    (hG : Greedy true n B) (hAn : A < n) (hl : Locked n A)
    (ha : 1 < a) (haA : a ≤ A) (hB : B a)
    (hq : q.Prime) (hqa : q ∣ a-1) : q ≤ 3 := by
  by_contra! hq3
  have hqA := Nat.le_of_dvd (by omega : 0 < a-1) hqa
  have hq1 := hl q hq hq3 (by omega)
  have hqna : q ∣ n-a := by
    rw [show n-a = (n-1)-(a-1) by omega]
    exact Nat.dvd_sub hq1 hqa
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,hqna,hq1⟩)
    (((hG a).mp hB).2.2 1 ha (Or.inl (locked_one_selected hG (by omega))))

/-- All eligible primes in the residue class 2 mod 3 produce distinct
quarter-rough rejected targets at 1+2p, owned by the same real offset 1. -/
theorem locked_quarter_target {n A p : ℕ} {B : ℕ → Prop}
    (hG : Greedy true n B) (hAn : A < n) (hn : 6 ∣ n)
    (hl : Locked n A) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hpmod : p % 3 = 2) (haA : 1+2*p ≤ A) :
    B 1 ∧ OwnerTarget n 1 p ∧ ¬ B (1+2*p) := by
  have hB := locked_one_selected hG (by omega)
  have hp1 := hl p hp (by omega) (by omega)
  have hpa : p ∣ n-(1+2*p) := by
    rw [show n-(1+2*p) = (n-1)-2*p by omega]
    exact Nat.dvd_sub hp1 (dvd_mul_left p 2)
  have hn2 : 2 ∣ n := dvd_trans (by decide : 2 ∣ 6) hn
  have hn3 : 3 ∣ n := dvd_trans (by decide : 3 ∣ 6) hn
  have hc : Quarter n (1+2*p) := by
    intro q hq hqd
    by_contra! hsmall
    have hqA : q ≤ A := by omega
    by_cases h2 : q = 2
    · subst q
      simp only [Nat.dvd_iff_mod_eq_zero] at hn2 hqd
      omega
    by_cases h3 : q = 3
    · subst q
      simp only [Nat.dvd_iff_mod_eq_zero] at hn3 hqd
      omega
    have hq3 : 3 < q := by have := hq.two_le; omega
    have hq1 := hl q hq hq3 hqA
    have hqp : q ∣ 2*p := by
      rw [← show (n-1)-(n-(1+2*p)) = 2*p by omega]
      exact Nat.dvd_sub hq1 hqd
    rcases hq.dvd_mul.mp hqp with h | h
    · have := Nat.le_of_dvd (by decide : 0 < 2) h
      omega
    · rcases (Nat.dvd_prime hp).mp h with h | h
      · have := hq.two_le
        omega
      · omega
  refine ⟨hB,⟨hp,by decide,by omega,hp1,hc⟩,?_⟩
  intro ha
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hpa,hp1⟩)
    (((hG _).mp ha).2.2 1 (by omega) (Or.inl hB))

private theorem prime_dvd_six_le {q : ℕ} (hq : q.Prime) (hd : q ∣ 6) : q ≤ 3 := by
  have hd' : q ∣ 2*3 := hd
  rcases hq.dvd_mul.mp hd' with h | h
  · exact (Nat.le_of_dvd (by decide : 0 < 2) h).trans (by decide)
  · exact Nat.le_of_dvd (by decide : 0 < 3) h

/-- Explicit endpoints retain the exact prime-factor cap Y=3. -/
theorem six_power_cap (e : ℕ) {q : ℕ} (hq : q.Prime) (hd : q ∣ 6^e) :
    q ≤ 3 :=
  prime_dvd_six_le hq (hq.dvd_of_dvd_pow hd)

/-- Fermat gives a simultaneous lock, with no unrestricted CRT residue or
additional prime factor of the endpoint. -/
theorem factorial_lock (A k : ℕ) : Locked (6^(A.factorial*k)) A := by
  intro q hq hq3 hqA
  have hcop : Nat.Coprime 6 q := by
    apply Nat.Coprime.symm
    rw [hq.coprime_iff_not_dvd]
    intro h
    exact (not_le_of_gt hq3) (prime_dvd_six_le hq h)
  have hdiv : q-1 ∣ A.factorial*k :=
    dvd_trans (Nat.dvd_factorial (by omega) (by omega)) (dvd_mul_right _ _)
  obtain ⟨r, hr⟩ := hdiv
  have hmod := (Nat.ModEq.pow_card_sub_one_eq_one hq hcop).pow r
  rw [← pow_mul, one_pow, ← hr] at hmod
  exact Nat.dvd_iff_mod_eq_zero.mpr (Nat.sub_mod_eq_zero_of_mod_eq hmod)

/-- Every finite prefix and height requirement can be met at an explicit
power of 6, entirely below the cubic cutoff. -/
theorem factorial_endpoint (A H : ℕ) :
    ∃ n, H < n ∧ A < n ∧ A^2 < n ∧ A^3 < n ∧ 6 ∣ n ∧
      Locked n A ∧ (∀ q, q.Prime → q ∣ n → q ≤ 3) := by
  let k := H + A^3 + A^2 + A + 1
  let e := A.factorial*k
  have hk : k ≤ e := Nat.le_mul_of_pos_left k (Nat.factorial_pos A)
  have hpos : 0 < e := by dsimp [k] at hk; omega
  have hbig : e < 6^e := Nat.lt_pow_self (by decide)
  have hd : 6 ∣ 6^e := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    rw [hj,pow_succ]
    exact dvd_mul_left _ _
  refine ⟨6^e, ?_, ?_, ?_, ?_, hd, factorial_lock A k, ?_⟩
  all_goals try (dsimp [k] at hk; omega)
  exact fun q hq hqd => six_power_cap e hq hqd

private theorem smooth23 (m : ℕ) (hm : 0 < m)
    (h : ∀ q, q.Prime → q ∣ m → q ≤ 3) :
    ∃ i j : ℕ, m = 2^i*3^j := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h1 : m = 1
    · exact ⟨0,0,by simp [h1]⟩
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd h1
    have hple := h p hp hpd
    have hp2 := hp.two_le
    obtain ⟨k,hk⟩ := hpd
    have hkpos : 0 < k := by
      by_contra! hzero
      have : k = 0 := by omega
      simp [this] at hk
      omega
    have hkl : k < m := by nlinarith
    obtain ⟨i,j,he⟩ := ih k hkl hkpos (by
      intro q hq hqk
      apply h q hq
      rw [hk]
      exact dvd_mul_of_dvd_right hqk p)
    have hcases : p = 2 ∨ p = 3 := by omega
    rcases hcases with h2 | h3
    · refine ⟨i+1,j,?_⟩
      rw [hk,h2,he,pow_succ]
      ring
    · refine ⟨i,j+1,?_⟩
      rw [hk,h3,he,pow_succ]
      ring

private theorem geom_half (k : ℕ) :
    (∑ i ∈ Finset.range k, ((1:ℚ)/2)^i) = 2*(1-((1:ℚ)/2)^k) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ,ih,pow_succ]
    ring

private theorem geom_third (k : ℕ) :
    (∑ i ∈ Finset.range k, ((1:ℚ)/3)^i) = (3/2)*(1-((1:ℚ)/3)^k) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ,ih,pow_succ]
    ring

/-- Uniform selected weight after offset 1, with no upper bound on the
number of rejected quarter-rough targets. -/
theorem locked_tail_weight {n A : ℕ} {B : ℕ → Prop}
    (hG : Greedy true n B) (hAn : A < n) (hl : Locked n A)
    (S : Finset ℕ) (hs : ∀ a ∈ S, 1 < a ∧ a ≤ A ∧ B a) :
    (∑ a ∈ S, (1:ℚ)/a) ≤ 3 := by
  classical
  have hf : ∀ a ∈ S, ∃ ij : ℕ × ℕ, a-1=2^ij.1*3^ij.2 := by
    intro a ha
    obtain ⟨h1,hA,hB⟩ := hs a ha
    obtain ⟨i,j,hij⟩ := smooth23 (a-1) (by omega)
      (fun q hq hqd => locked_selected_smooth hG hAn hl h1 hA hB hq hqd)
    exact ⟨(i,j),hij⟩
  let f : ℕ → ℕ × ℕ := fun a =>
    if h : a ∈ S then Classical.choose (hf a h) else (0,0)
  have he (a : ℕ) (ha : a ∈ S) : a-1=2^(f a).1*3^(f a).2 := by
    simpa [f,ha] using Classical.choose_spec (hf a ha)
  have hi : Set.InjOn f (S : Set ℕ) := by
    intro a ha b hb hab
    change a ∈ S at ha
    change b ∈ S at hb
    have h1 := he a ha
    have h2 := he b hb
    rw [hab] at h1
    have ha1 := (hs a ha).1
    have hb1 := (hs b hb).1
    omega
  let R := Finset.range (A+1)
  have hsub : S.image f ⊆ R ×ˢ R := by
    intro ij hij
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hij
    have haA := (hs a ha).2.1
    have h2 : 2^(f a).1 ≤ a-1 := by
      rw [he a ha]
      exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
    have h3 : 3^(f a).2 ≤ a-1 := by
      rw [he a ha]
      exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
    have hi2 : (f a).1 < 2^(f a).1 := Nat.lt_pow_self (by decide)
    have hi3 : (f a).2 < 3^(f a).2 := Nat.lt_pow_self (by decide)
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
      Finset.mem_range.mpr (by omega)⟩
  let w : ℕ × ℕ → ℚ := fun ij => ((1:ℚ)/2)^ij.1*((1:ℚ)/3)^ij.2
  have h2 : (∑ i ∈ R, ((1:ℚ)/2)^i) ≤ 2 := by
    dsimp [R]
    rw [geom_half]
    have hn : 0 ≤ ((1:ℚ)/2)^(A+1) := by positivity
    linarith
  have h3 : (∑ i ∈ R, ((1:ℚ)/3)^i) ≤ 3/2 := by
    dsimp [R]
    rw [geom_third]
    have hn : 0 ≤ ((1:ℚ)/3)^(A+1) := by positivity
    linarith
  calc
    _ ≤ ∑ a ∈ S, w (f a) := by
      apply Finset.sum_le_sum
      intro a ha
      have hp : 0 < a-1 := by have := (hs a ha).1; omega
      dsimp [w]
      have heq : ((a-1 : ℕ) : ℚ) = (2:ℚ)^(f a).1*(3:ℚ)^(f a).2 := by
        exact_mod_cast he a ha
      rw [div_pow,div_pow,one_pow,one_pow,one_div_mul_one_div,← heq]
      apply one_div_le_one_div_of_le
      · exact_mod_cast hp
      · exact_mod_cast Nat.sub_le a 1
    _ = ∑ ij ∈ S.image f, w ij := (Finset.sum_image hi).symm
    _ ≤ ∑ ij ∈ R ×ˢ R, w ij :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ij _ _ => by dsimp [w]; positivity)
    _ = (∑ i ∈ R, ((1:ℚ)/2)^i) * (∑ j ∈ R, ((1:ℚ)/3)^j) := by
      rw [Finset.sum_product,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
    _ ≤ (2:ℚ)*(3/2) := mul_le_mul h2 h3
      (Finset.sum_nonneg (fun _ _ => by positivity)) (by norm_num)
    _ = 3 := by norm_num

theorem locked_prefix_weight {n A : ℕ} {B : ℕ → Prop}
    (hG : Greedy true n B) (hAn : A < n) (hl : Locked n A)
    (S : Finset ℕ) (hs : ∀ a ∈ S, a ≤ A ∧ B a) :
    (∑ a ∈ S, (1:ℚ)/a) ≤ 4 := by
  classical
  have htail : (∑ a ∈ S.erase 1, (1:ℚ)/a) ≤ 3 := by
    apply locked_tail_weight hG hAn hl
    intro a ha
    obtain ⟨hne,ham⟩ := Finset.mem_erase.mp ha
    obtain ⟨hA,hB⟩ := hs a ham
    have hp := ((hG a).mp hB).1
    exact ⟨by omega,hA,hB⟩
  by_cases h1 : 1 ∈ S
  · rw [← Finset.sum_erase_add S (fun a => (1:ℚ)/a) h1]
    norm_num only [Nat.cast_one, div_one]
    calc
      _ ≤ (3:ℚ)+1 := add_le_add_left htail 1
      _ = 4 := by norm_num
  · rw [Finset.erase_eq_of_notMem h1] at htail
    linarith

#print axioms factorial_endpoint
#print axioms smooth23
#print axioms locked_tail_weight
#print axioms locked_prefix_weight

#print axioms locked_one_selected
#print axioms locked_selected_smooth
#print axioms locked_quarter_target
#print axioms six_power_cap
#print axioms factorial_lock
end Erdos460.HalfRough
