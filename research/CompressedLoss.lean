/-
Copyright 2026 Sven Hardy Benson
SPDX-License-Identifier: MIT
-/
import FreshLoss
import RoughTail460

open Finset
namespace Erdos460.Quotient
open ProblemSpec
noncomputable section
open scoped Classical



def units (D : ℕ) := (range D).filter fun r => Nat.Coprime r D
def pooled (D L : ℕ) : ℝ := ((units D).card : ℝ) * budget D L
def initialCost (D : ℕ) : ℝ := ∑ q ∈ Icc 1 D, 1/(q:ℝ)

private theorem mod_unit {m D : ℕ} : Nat.Coprime (m%D) D ↔ Nat.Coprime m D := by
  unfold Nat.Coprime
  rw [← Nat.gcd_rec D m,Nat.gcd_comm D m]

private theorem apart {x y D : ℕ} (_hd : 0 < D) (lt : x < y)
    (eq : x % D = y % D) : x+D ≤ y := by
  have a := Nat.mod_add_div x D
  have b := Nat.mod_add_div y D
  rw [eq] at a
  have h : x/D < y/D := by
    by_contra! le
    have := Nat.mul_le_mul_left D le
    omega
  have c := Nat.mul_le_mul_left D (show x/D+1 ≤ y/D from h)
  rw [Nat.mul_succ] at c
  omega

private theorem code_inj {N D t : ℕ} (hd : 0 < D) (S : Finset ℕ)
    (hs : ∀ m ∈ S, m+t ≤ N) :
    Set.InjOn (fun m => ((N-m-t)/D,m%D)) ↑S := by
  have aux : ∀ i ∈ S, ∀ j ∈ S, i < j → i%D = j%D →
      (N-i-t)/D ≠ (N-j-t)/D := by
    intro i hi j hj lt eq same
    have := apart hd lt eq
    have := hs j hj
    have a := Nat.mod_add_div (N-i-t) D
    have b := Nat.mod_add_div (N-j-t) D
    rw [same] at a
    have := Nat.mod_lt (N-i-t) hd
    omega
  intro i hi j hj e
  obtain ⟨a,b⟩ := Prod.mk.inj e
  rcases lt_trichotomy i j with h | h | h
  · exact (aux i hi j hj h b a).elim
  · exact h
  · exact (aux j hj i hi h b.symm a.symm).elim

def window (n D W : ℕ) := (Ico (n-W) n).filter fun m => Nat.Coprime m D

theorem pooled_lower {n D L : ℕ} (hd : 0 < D) (hn : L*D < n) :
    pooled D L ≤ weight n (window n D (L*D)) := by
  let S := Ico (n-L*D) n
  let c := fun m : ℕ => ((n-m-1)/D,m%D)
  have inj : Set.InjOn c ↑S := code_inj hd S (by
    intro m hm
    exact (mem_Ico.mp hm).2)
  have sub : S.image c ⊆ (range L) ×ˢ (range D) := by
    intro x hx
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hx
    obtain ⟨lo,lt⟩ := mem_Ico.mp hm
    exact mem_product.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul hd).mpr
      (by omega : n-m-1 < L*D)),mem_range.mpr (Nat.mod_lt _ hd)⟩
  have full : S.image c = (range L) ×ˢ (range D) := by
    apply eq_of_subset_of_card_le sub
    rw [card_product,card_range,card_range,card_image_of_injOn inj]
    unfold S
    rw [Nat.card_Ico]
    omega
  let A := window n D (L*D)
  have inc : (range L) ×ˢ (units D) ⊆ A.image c := by
    intro x hx
    obtain ⟨h1,h2⟩ := mem_product.mp hx
    have h : x ∈ S.image c := by
      rw [full]
      exact mem_product.mpr ⟨h1,(mem_filter.mp h2).1⟩
    obtain ⟨m,hm,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨m,mem_filter.mpr ⟨hm,
      mod_unit.mp (mem_filter.mp h2).2⟩,rfl⟩
  let f := fun z : ℕ × ℕ => 1/(((z.1+1:ℕ):ℝ)*D)
  have b := sum_le_sum_of_subset_of_nonneg (f := f) inc
    (fun _ _ _ => by unfold f; positivity)
  have ia : Set.InjOn c ↑A := fun _ hi _ hj e =>
    inj (mem_filter.mp hi).1 (mem_filter.mp hj).1 e
  rw [sum_image ia,sum_product] at b
  have shift : (∑ i ∈ range L, 1/(((i+1:ℕ):ℝ)*D)) = budget D L := by
    unfold budget
    refine sum_bij (fun i _ => i+1) ?_ ?_ ?_ ?_
    · simp only [mem_range,mem_Icc]; intros; omega
    · intros; omega
    · intro i hi
      obtain ⟨_,_⟩ := mem_Icc.mp hi
      exact ⟨i-1,mem_range.mpr (by omega),by omega⟩
    · intros; rfl
  unfold pooled
  rw [← shift, mul_sum]
  refine le_trans (le_of_eq ?_) (le_trans b ?_)
  · apply sum_congr rfl
    intro i _
    simp [f]
  · apply sum_le_sum
    intro m hm
    have lt := (mem_Ico.mp (mem_filter.mp hm).1).2
    have a := Nat.mod_add_div (n-m-1) D
    have := Nat.mod_lt (n-m-1) hd
    have le : n-m ≤ ((n-m-1)/D+1)*D := by
      rw [add_mul,one_mul,Nat.mul_comm ((n-m-1)/D)]
      omega
    apply one_div_le_one_div_of_le
    · exact_mod_cast (show 0 < n-m by omega)
    · dsimp [c]
      exact_mod_cast le

/-- The early quotient offsets share the residue of the actual quotient. -/
def headCost (N D : ℕ) : ℝ := weight N (window N D (D-1))

theorem head_le (N D : ℕ) : headCost N D ≤ initialCost D := by
  let T := window N D (D-1)
  have hs : ∀ m ∈ T, m < N ∧ N-m ≤ D := by
    intro m hm
    obtain ⟨lo,lt⟩ := mem_Ico.mp (mem_filter.mp hm).1
    exact ⟨lt,by omega⟩
  have near : weight N T ≤ initialCost D := by
    have inc : T.image (fun m => N-m) ⊆ Icc 1 D := by
      intro x hx
      obtain ⟨m,hm,rfl⟩ := mem_image.mp hx
      have := hs m hm
      exact mem_Icc.mpr (by constructor <;> omega)
    have b := sum_le_sum_of_subset_of_nonneg (f := fun q : ℕ => 1/(q:ℝ)) inc
      (fun _ _ _ => by positivity)
    rw [sum_image (by
      intro i hi j hj eq
      have := (hs i hi).1
      have := (hs j hj).1
      dsimp at eq
      omega)] at b
    exact b
  exact near

theorem pooled_upper {N D L : ℕ} (hd : 0 < D) (S : Finset ℕ)
    (hs : ∀ m ∈ S, m < N ∧ N-m ≤ L*D ∧ Nat.Coprime m D) :
    weight N S ≤ headCost N D + pooled D L := by
  let T := S.filter fun m => N-m < D
  let A := S.filter fun m => ¬ N-m < D
  have near : weight N T ≤ headCost N D := by
    unfold headCost weight
    apply sum_le_sum_of_subset_of_nonneg
    · intro m hm
      obtain ⟨h,k⟩ := mem_filter.mp hm
      obtain ⟨lt,_,cp⟩ := hs m h
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,lt⟩,cp⟩
    · intro i _ _
      positivity
  have far : weight N A ≤ pooled D L := by
    let c := fun m : ℕ => ((N-m)/D,m%D)
    have inj : Set.InjOn c ↑A := code_inj (N := N) (t := 0) hd A
      (fun m hm => (hs m (mem_filter.mp hm).1).1.le)
    have inc : A.image c ⊆ (Icc 1 L) ×ˢ (units D) := by
      intro x hx
      obtain ⟨m,hm,rfl⟩ := mem_image.mp hx
      obtain ⟨h,k⟩ := mem_filter.mp hm
      obtain ⟨_,le,cp⟩ := hs m h
      have b := Nat.div_mul_le_self (N-m) D
      refine mem_product.mpr ⟨mem_Icc.mpr ⟨?_,?_⟩,mem_filter.mpr
        ⟨mem_range.mpr (Nat.mod_lt _ hd),mod_unit.mpr cp⟩⟩
      · exact (Nat.le_div_iff_mul_le hd).mpr (by rw [one_mul]; omega)
      · exact Nat.le_of_mul_le_mul_right (b.trans le) hd
    let f := fun z : ℕ × ℕ => 1/((z.1:ℝ)*D)
    have b := sum_le_sum_of_subset_of_nonneg (f := f) inc
      (fun _ _ _ => by unfold f; positivity)
    rw [sum_image inj,sum_product] at b
    refine le_trans ?_ (le_trans b (le_of_eq ?_))
    · apply sum_le_sum
      intro m hm
      have pos : 0 < (N-m)/D := Nat.div_pos (by
        have := (mem_filter.mp hm).2
        omega) hd
      unfold f c
      dsimp
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast Nat.div_mul_le_self (N-m) D
    · unfold pooled budget
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      simp [f]
  refine le_trans (le_of_eq ?_) (add_le_add near far)
  unfold weight T A
  exact (sum_filter_add_sum_filter_not S _ _).symm

def band (n B W : ℕ) := (Ioc B W).filter fun p =>
  ∃ m : ℕ, m+p ≤ n ∧ n-m ≤ W ∧ p ∈ deaths (m+p)

def loadBand (n B W : ℕ) : ℝ := ∑ p ∈ band n B W, 1/(p:ℝ)

theorem joint_bound {n B D L : ℕ} (hb : 2 ≤ B) (hd : 0 < D)
    (wheel : ∀ p : ℕ, p.Prime → p ≤ B → p ∣ D) (hn : L*D < n) :
    pooled D L ≤ forcedWeight n + ∑ p ∈ band n B (L*D), (headCost (n/p) D + pooled D L) * (1/(p:ℝ)) := by
  let I := window n D (L*D)
  let P := band n B (L*D)
  let hit := fun p m : ℕ => p ∣ m ∧ p ≤ n-m
  have bounds : ∀ m ∈ I, 1 ≤ m ∧ m < n ∧ n-m ≤ L*D ∧ Nat.Coprime m D := by
    intro m hm
    obtain ⟨hi,cp⟩ := mem_filter.mp hm
    obtain ⟨lo,lt⟩ := mem_Ico.mp hi
    exact ⟨by omega,lt,by omega,cp⟩
  have cover : ∀ m ∈ I, m ∉ roughSet n → ∃ p ∈ P, hit p m := by
    intro m hm bad
    obtain ⟨lo,lt,cap,cp⟩ := bounds m hm
    have fail : ¬ Rough m (n-m) := fun h =>
      bad (mem_filter.mpr ⟨mem_Ico.mpr ⟨lo,lt⟩,h⟩)
    unfold Rough at fail
    push Not at fail
    obtain ⟨ne,q,hq,dq,lq⟩ := fail
    let p := m.minFac
    have hp : p.Prime := Nat.minFac_prime ne
    have d : p ∣ m := Nat.minFac_dvd _
    have small : p ≤ q := Nat.minFac_le_of_dvd hq.two_le dq
    have large : B < p := by
      by_contra! le
      have dvd := Nat.dvd_gcd d (wheel p hp le)
      rw [cp.gcd_eq_one] at dvd
      exact hp.not_dvd_one dvd
    refine ⟨p,?_,d,by omega⟩
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨large,by omega⟩,m,by omega,cap,?_⟩
    refine mem_filter.mpr ⟨mem_Ico.mpr (by constructor <;> omega),hp,
      dvd_add d (dvd_refl p),?_⟩
    rw [Nat.add_sub_cancel]
    refine mem_filter.mpr ⟨mem_Ico.mpr (by constructor <;> omega),Or.inr ?_⟩
    intro t ht dt
    have : p ≤ t := Nat.minFac_le_of_dvd ht.two_le dt
    omega

  let w := fun m : ℕ => 1/((n-m:ℕ):ℝ)
  have per : ∀ p ∈ P, (∑ m ∈ I.filter (hit p), w m) ≤
      (headCost (n/p) D + pooled D L) * (1/(p:ℝ)) := by
    intro p hp
    have pl := (mem_Ioc.mp (mem_filter.mp hp).1).1
    have pp : 0 < p := by omega
    let S := I.filter (hit p)
    have data : ∀ m ∈ S, m/p*p = m ∧ m/p < n/p ∧ n/p-m/p ≤ L*D ∧
        Nat.Coprime (m/p) D ∧ (n/p-m/p)*p ≤ n-m := by
      intro m hm
      obtain ⟨hi,d,le⟩ := mem_filter.mp hm
      obtain ⟨_,lt,cap,cp⟩ := bounds m hi
      have eq := Nat.div_mul_cancel d
      have h : m/p+1 ≤ n/p := (Nat.le_div_iff_mul_le pp).mpr (by
        rw [add_mul,one_mul,eq]; omega)
      have b : (n/p-m/p)*p ≤ n-m := by
        rw [Nat.sub_mul,eq]
        exact Nat.sub_le_sub_right (Nat.div_mul_le_self n p) m
      have a := Nat.mul_le_mul_left (n/p-m/p) (show 1 ≤ p by omega)
      rw [mul_one] at a
      have dm : m/p ∣ m := ⟨p,eq.symm⟩
      exact ⟨eq,h,a.trans (b.trans cap),Nat.Coprime.of_dvd_left dm cp,b⟩
    have inj : Set.InjOn (fun m => m/p) ↑S := by
      intro i hi j hj eq
      exact (data i hi).1.symm.trans ((congrArg (fun u => u*p) eq).trans (data j hj).1)
    have up := pooled_upper (N := n/p) (L := L) hd (S.image (fun m => m/p)) (by
      intro x hx
      obtain ⟨m,hm,rfl⟩ := mem_image.mp hx
      obtain ⟨_,a,b,c,_⟩ := data m hm
      exact ⟨a,b,c⟩)
    unfold weight at up
    rw [sum_image inj] at up
    refine le_trans ?_ (mul_le_mul_of_nonneg_right up (by positivity : (0:ℝ) ≤ 1/(p:ℝ)))
    rw [sum_mul]
    apply sum_le_sum
    intro m hm
    obtain ⟨_,lt,_,_,b⟩ := data m hm
    have pos : 0 < n/p-m/p := by omega
    rw [div_mul_div_comm,one_mul]
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast b
  have pay := sum_le_sum per
  have good : (∑ m ∈ I.filter (fun m => m ∈ roughSet n), w m) ≤ forcedWeight n :=
    sum_le_sum_of_subset_of_nonneg (f := w) (fun _ h => (mem_filter.mp h).2)
      (fun _ _ _ => by unfold w; positivity)
  refine le_trans (pooled_lower hd hn) (le_trans ?_ (add_le_add good pay))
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

theorem compressed_bound {n B D L : ℕ} (hb : 2 ≤ B) (hd : 0 < D)
    (wheel : ∀ p : ℕ, p.Prime → p ≤ B → p ∣ D) (hn : L*D < n) :
    pooled D L ≤ forcedWeight n + (initialCost D + pooled D L) * loadBand n B (L*D) := by
  refine le_trans (joint_bound hb hd wheel hn) (add_le_add le_rfl ?_)
  unfold loadBand
  rw [mul_sum]
  apply sum_le_sum
  intro p _
  exact mul_le_mul_of_nonneg_right (add_le_add (head_le _ _) le_rfl) (by positivity)

theorem compressed_pressure {n B D L : ℕ} {C ε : ℝ} (hb : 2 ≤ B) (hd : 0 < D)
    (wheel : ∀ p : ℕ, p.Prime → p ≤ B → p ∣ D) (hn : L*D < n)
    (low : forcedWeight n ≤ C)
    (scale : C + initialCost D ≤ ε*(initialCost D + pooled D L)) :
    1-ε ≤ loadBand n B (L*D) := by
  have pos : 0 < initialCost D + pooled D L := by
    have a : 0 < initialCost D := by
      apply sum_pos
      · intro i hi
        have : 0 < i := (mem_Icc.mp hi).1
        positivity
      · exact ⟨1,mem_Icc.mpr ⟨le_rfl,hd⟩⟩
    unfold pooled budget
    positivity
  apply le_of_mul_le_mul_left _ pos
  linarith only [compressed_bound hb hd wheel hn,low,scale]

/-- No single dyadic window can support near-unit pressure, even
without using the extra restrictions on which primes can die. -/
theorem dyadic_cap (n B : ℕ) (hb : 2 ≤ B) : loadBand n B (2*B) ≤ 1/2 := by
  let P := band n B (2*B)
  have odd : ∀ p ∈ P, p % 2 = 1 := by
    intro p hp
    have lt := (mem_Ioc.mp (mem_filter.mp hp).1).1
    obtain ⟨m,_,_,d⟩ := (mem_filter.mp hp).2
    have pr := (mem_filter.mp d).2.1
    by_contra h
    rcases (Nat.dvd_prime pr).mp (by omega : 2 ∣ p) with a | a <;> omega
  have inj : Set.InjOn (fun p => p/2) ↑P := by
    intro p hp q hq e
    have := odd p hp
    have := odd q hq
    dsimp at e
    omega
  have inc : P.image (fun p => p/2) ⊆ Ico (B/2) B := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨lo,hi⟩ := mem_Ioc.mp (mem_filter.mp hp).1
    have := odd p hp
    exact mem_Ico.mpr (by constructor <;> omega)
  have card := card_le_card inc
  rw [card_image_of_injOn inj,Nat.card_Ico] at card
  have cap : 2*(P.card:ℝ) ≤ (B:ℝ)+1 := by
    exact_mod_cast (show 2*P.card ≤ B+1 by omega)
  calc
    loadBand n B (2*B) ≤ ∑ _p ∈ P, 1/((B:ℝ)+1) := by
      apply sum_le_sum
      intro p hp
      have lt := (mem_Ioc.mp (mem_filter.mp hp).1).1
      exact one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast (show B+1 ≤ p by omega))
    _ ≤ 1/2 := by
      rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,div_le_div_iff₀
        (by positivity) (by norm_num)]
      linarith

/-- An explicit logarithmic threshold. D can be the product of the
primes through B. The count of units is the full Euler totient. -/
theorem logarithmic_window {n B D L : ℕ} {C ε : ℝ} (hb : 2 ≤ B) (hd : 0 < D)
    (wheel : ∀ p : ℕ, p.Prime → p ≤ B → p ∣ D) (hn : L*D < n)
    (low : forcedWeight n ≤ C) (he : 0 ≤ ε)
    (scale : (C + initialCost D)*D ≤ ε*((units D).card * Real.log ((L:ℝ)+1))) :
    1-ε ≤ loadBand n B (L*D) := by
  have b := log_add_one_le_harmonic L
  rw [harmonic_eq_sum_Icc,Rat.cast_sum] at b
  simp only [Rat.cast_inv,Rat.cast_natCast,Nat.cast_add,Nat.cast_one] at b
  have eq : budget D L = (∑ i ∈ Icc 1 L, (i:ℝ)⁻¹) / D := by
    unfold budget
    rw [sum_div]
    apply sum_congr rfl
    intro i _
    rw [div_eq_mul_inv,one_mul,mul_inv_rev,div_eq_mul_inv,mul_comm]
  have x : (units D).card * Real.log ((L:ℝ)+1) ≤ pooled D L * D := by
    unfold pooled
    rw [eq,mul_assoc,div_mul_cancel₀ _ (by positivity : (D:ℝ) ≠ 0)]
    exact mul_le_mul_of_nonneg_left b (by positivity)
  apply compressed_pressure hb hd wheel hn low
  have cost : 0 ≤ initialCost D := by unfold initialCost; positivity
  have base : C + initialCost D ≤ ε * pooled D L := by
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < D)
    rw [mul_assoc]
    exact scale.trans (mul_le_mul_of_nonneg_left x he)
  exact base.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left cost) he)

end
end Erdos460.Quotient
#print axioms Erdos460.Quotient.pooled_lower
#print axioms Erdos460.Quotient.pooled_upper
#print axioms Erdos460.Quotient.compressed_bound
#print axioms Erdos460.Quotient.compressed_pressure
#print axioms Erdos460.Quotient.joint_bound
#print axioms Erdos460.Quotient.head_le
#print axioms Erdos460.Quotient.dyadic_cap
#print axioms Erdos460.Quotient.logarithmic_window
