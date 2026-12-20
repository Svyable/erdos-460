/-
Copyright 2026 Sven Hardy Benson
SPDX-License-Identifier: MIT
-/
import CompressedLoss
import RoughTail460

open Finset
namespace Erdos460.Quotient
open ProblemSpec
noncomputable section
open scoped Classical




/-- Translates whose offsets are in (B,2B]. -/
def shell (n B : ℕ) := (Ico (n-2*B) (n-B)).filter fun m => 1 ≤ m

def sifted (n B : ℕ) := (shell n B).filter fun m => Rough m B

def live (n B : ℕ) := (shell n B).filter fun m => m ∈ roughSet n

def occupied (n B : ℕ) :=
  ((sifted n B) \ (live n B)).image Nat.minFac

def slot (n p : ℕ) := (n/p-1)*p

def debitShell (n B : ℕ) : ℝ :=
  ∑ p ∈ occupied n B, 1/(((n%p:ℕ):ℝ)+p)

private theorem shell_iff {m n B : ℕ} :
    m ∈ shell n B ↔ 1 ≤ m ∧ m < n ∧ B < n-m ∧ n-m ≤ 2*B := by
  simp only [shell,mem_filter,mem_Ico]
  omega

private theorem decode {m n B : ℕ} (h : m ∈ sifted n B \ live n B) :
    B < m.minFac ∧ m.minFac ≤ n-m ∧ m = slot n m.minFac ∧
      n-m = n%m.minFac + m.minFac := by
  obtain ⟨hs,bad⟩ := mem_sdiff.mp h
  obtain ⟨hi,hr⟩ := mem_filter.mp hs
  obtain ⟨lo,lt,_,cap⟩ := shell_iff.mp hi
  have fail : ¬ Rough m (n-m) := fun r =>
    bad (mem_filter.mpr ⟨hi,mem_filter.mpr ⟨mem_Ico.mpr ⟨lo,lt⟩,r⟩⟩)
  unfold Rough at fail
  push Not at fail
  obtain ⟨ne,q,hq,dq,lq⟩ := fail
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime ne
  have d : p ∣ m := Nat.minFac_dvd _
  have low : B < p := (hr.resolve_left ne) p hp d
  have le : p ≤ n-m := (Nat.minFac_le_of_dvd hq.two_le dq).trans lq
  have eq := Nat.div_mul_cancel d
  have lower : m/p+1 ≤ n/p := (Nat.le_div_iff_mul_le hp.pos).mpr (by
    rw [add_mul,one_mul,eq]; omega)
  have upper : n/p < m/p+2 := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by
    rw [add_mul,eq]; omega)
  have a := Nat.mod_add_div n p
  rw [Nat.mul_comm p,show n/p = m/p+1 by omega,add_mul,eq,one_mul] at a
  refine ⟨low,le,?_,show n-m = n%p+p by omega⟩
  change m = (n/p-1)*p
  rw [show n/p = m/p+1 by omega,Nat.add_sub_cancel,eq]

theorem occupied_iff {n B p : ℕ} :
    p ∈ occupied n B ↔ B < p ∧ p.Prime ∧
      slot n p ∈ shell n B ∧ (slot n p).minFac = p ∧ p ≤ n-slot n p := by
  constructor
  · intro h
    obtain ⟨m,hm,rfl⟩ := mem_image.mp h
    obtain ⟨low,le,eq,_⟩ := decode hm
    have hi := (mem_filter.mp (mem_sdiff.mp hm).1).1
    have ne : m ≠ 1 := by
      intro one
      have bad := (mem_sdiff.mp hm).2
      have a := shell_iff.mp hi
      exact bad (mem_filter.mpr ⟨hi,mem_filter.mpr ⟨mem_Ico.mpr ⟨a.1,a.2.1⟩,Or.inl one⟩⟩)
    rw [← eq]
    exact ⟨low,Nat.minFac_prime ne,hi,rfl,le⟩
  · rintro ⟨low,pr,hi,eq,le⟩
    refine mem_image.mpr ⟨slot n p,mem_sdiff.mpr ⟨mem_filter.mpr ⟨hi,Or.inr ?_⟩,?_⟩,eq⟩
    · intro q hq dq
      have := Nat.minFac_le_of_dvd hq.two_le dq
      omega
    · intro h
      have d := Nat.minFac_dvd (slot n p)
      rw [eq] at d
      rcases (mem_filter.mp (mem_filter.mp h).2).2 with one | r
      · rw [one] at d
        exact pr.not_dvd_one d
      · exact (r p pr d).not_ge le

/-- Exact harmonic loss with the actual remainder of n at every prime. -/
theorem shell_balance (n B : ℕ) :
    weight n (live n B) + debitShell n B = weight n (sifted n B) := by
  have sub : live n B ⊆ sifted n B := by
    intro m hm
    obtain ⟨hi,h⟩ := mem_filter.mp hm
    have a := (shell_iff.mp hi).2.2.1
    refine mem_filter.mpr ⟨hi,?_⟩
    rcases (mem_filter.mp h).2 with one | r
    · exact Or.inl one
    · exact Or.inr fun p hp d => a.trans (r p hp d)
  have inj : Set.InjOn Nat.minFac ↑(sifted n B \ live n B) := by
    intro i hi j hj eq
    exact (decode hi).2.2.1.trans ((congrArg (slot n) eq).trans (decode hj).2.2.1.symm)
  have cost : debitShell n B = weight n (sifted n B \ live n B) := by
    unfold debitShell occupied weight
    rw [sum_image inj]
    apply sum_congr rfl
    intro m hm
    rw [(decode hm).2.2.2,Nat.cast_add]
  rw [cost,add_comm]
  unfold weight
  exact sum_sdiff sub

/-- Every smaller prime excludes the quotient residue 1. -/
theorem quotient_exclusion {n B p r : ℕ} (h : p ∈ occupied n B)
    (pr : r.Prime) (lt : r < p) : ¬ r ∣ n/p-1 := by
  intro d
  have dvd : r ∣ slot n p := dvd_mul_of_dvd_left d p
  have lo := Nat.minFac_le_of_dvd pr.two_le dvd
  rw [(occupied_iff.mp h).2.2.2.1] at lo
  omega

theorem incompatible_pair {n B p q : ℕ} (hb : 2 ≤ B)
    (hp : p ∈ occupied n B) (hq : q ∈ occupied n B) :
    n/p+1 ≠ n/q := by
  have pbig := (occupied_iff.mp hp).1
  have qbig := (occupied_iff.mp hq).1
  have a := quotient_exclusion hp Nat.prime_two (by omega)
  have b := quotient_exclusion hq Nat.prime_two (by omega)
  omega

def eligible (n B : ℕ) := (Ioc B (2*B)).filter fun p =>
  p.Prime ∧ n%p+p ≤ 2*B ∧ ∀ r : ℕ, r.Prime → r < p → ¬ r ∣ n/p-1

theorem eligible_bound (n B : ℕ) :
    weight n (sifted n B) ≤ weight n (live n B) +
      ∑ p ∈ eligible n B, 1/(((n%p:ℕ):ℝ)+p) := by
  have sub : occupied n B ⊆ eligible n B := by
    intro p h
    have pr := (occupied_iff.mp h).2.1
    have excl : ∀ r : ℕ, r.Prime → r < p → ¬ r ∣ n/p-1 :=
      fun _ hr lt => quotient_exclusion h hr lt
    obtain ⟨m,hm,rfl⟩ := mem_image.mp h
    obtain ⟨lo,le,_,eq⟩ := decode hm
    have cap := (shell_iff.mp (mem_filter.mp (mem_sdiff.mp hm).1).1).2.2.2
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨lo,le.trans cap⟩,pr,by omega,excl⟩
  rw [← shell_balance]
  exact add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg sub
    (fun _ _ _ => by positivity))

def aligned (n W : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ≤ W → p ∣ n

theorem aligned_empty {n W B : ℕ} (h : aligned n W) (_hb : 1 ≤ B) (hw : 2*B ≤ W)
    (hn : W+1 < n) : live n B = ∅ := by
  apply eq_empty_of_forall_notMem
  intro m hm
  obtain ⟨hi,hr⟩ := mem_filter.mp hm
  obtain ⟨_,_,lo,cap⟩ := shell_iff.mp hi
  obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd (by omega : n-m ≠ 1)
  have le := Nat.le_of_dvd (by omega : 0 < n-m) d
  have dm := Nat.dvd_sub (h p hp (by omega)) d
  rw [show n-(n-m) = m by omega] at dm
  rcases (mem_filter.mp hr).2 with one | r
  · omega
  · exact (r p hp dm).not_ge le

theorem aligned_full {n W B : ℕ} (h : aligned n W) (hw : 2*B ≤ W)
    (hn : W+1 < n) : occupied n B = (Ioc B (2*B)).filter Nat.Prime := by
  ext p
  constructor
  · intro hp
    have pr := (occupied_iff.mp hp).2.1
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hp
    obtain ⟨lo,le,_,_⟩ := decode hm
    have cap := (shell_iff.mp (mem_filter.mp (mem_sdiff.mp hm).1).1).2.2.2
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨lo,le.trans cap⟩,pr⟩
  · intro hp
    obtain ⟨hi,pr⟩ := mem_filter.mp hp
    obtain ⟨lo,cap⟩ := mem_Ioc.mp hi
    have pos := pr.pos
    have d := h p pr (by omega)
    have dm := Nat.dvd_sub d (dvd_refl p)
    have eq : slot n p = n-p := by
      unfold slot
      rw [Nat.sub_mul,one_mul,Nat.div_mul_cancel d]
    have mf : (n-p).minFac = p := by
      have le := Nat.minFac_le_of_dvd pr.two_le dm
      have q := Nat.minFac_prime (by omega : n-p ≠ 1)
      have dv := Nat.dvd_sub (h _ q (by omega)) (Nat.minFac_dvd (n-p))
      rw [show n-(n-p) = p by omega] at dv
      exact ((Nat.dvd_prime pr).mp dv).resolve_left q.ne_one
    rw [occupied_iff,eq,shell_iff]
    exact ⟨lo,pr,by omega,mf,by omega⟩

/-- Arbitrarily late simultaneous equality on every shell through W. -/
theorem simultaneous_equality (W K : ℕ) :
    ∃ n ≥ K, ∀ B : ℕ, 1 ≤ B → 2*B ≤ W →
      live n B = ∅ ∧ occupied n B = (Ioc B (2*B)).filter Nat.Prime ∧
      weight n (sifted n B) = ∑ p ∈ (Ioc B (2*B)).filter Nat.Prime, 1/(p:ℝ) := by
  let n := W.factorial*(K+W+2)
  have lo := Nat.mul_le_mul_right (K+W+2) (show 1 ≤ W.factorial from Nat.factorial_pos W)
  rw [one_mul] at lo
  have hn : W+1 < n := by unfold n; omega
  have h : aligned n W := fun p pr le =>
    dvd_mul_of_dvd_left (Nat.dvd_factorial pr.pos le) _
  refine ⟨n,by unfold n; omega,?_⟩
  intro B hb hw
  have empty := aligned_empty h hb hw hn
  have full := aligned_full h hw hn
  refine ⟨empty,full,?_⟩
  rw [← shell_balance,empty]
  unfold weight debitShell
  rw [sum_empty,zero_add,full]
  apply sum_congr rfl
  intro p hp
  obtain ⟨hi,pr⟩ := mem_filter.mp hp
  have := (mem_Ioc.mp hi).2
  rw [Nat.mod_eq_zero_of_dvd (h p pr (by omega)),Nat.cast_zero,zero_add]

/-- In the shortest shell containing an odd prime, its remainder is
at most one. Excluding the quotient residue one modulo two fixes it. -/
theorem tight_divisor {n p : ℕ} (even : 2 ∣ n) (big : 2 < p)
    (h : p ∈ occupied n ((p+1)/2)) : p ∣ n := by
  have excl := quotient_exclusion h Nat.prime_two big
  have two : 2 ∣ n/p := by omega
  have twice := dvd_mul_of_dvd_right two p
  have a := Nat.mod_add_div n p
  have rem : n%p+p ≤ 2*((p+1)/2) := by
    obtain ⟨m,hm,rfl⟩ := mem_image.mp h
    rw [← (decode hm).2.2.2]
    exact (shell_iff.mp (mem_filter.mp (mem_sdiff.mp hm).1).1).2.2.2
  exact Nat.dvd_of_mod_eq_zero (by omega)

theorem full_iff_aligned {n T : ℕ} (even : 2 ∣ n) (hn : 2*T+1 < n) :
    (∀ B : ℕ, 1 ≤ B → B ≤ T →
      occupied n B = (Ioc B (2*B)).filter Nat.Prime) ↔ aligned n (2*T) := by
  constructor
  · intro all p hp le
    by_cases eq : p = 2
    · exact eq.symm ▸ even
    have big : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm eq)
    have odd : p % 2 = 1 := by
      by_contra bad
      rcases (Nat.dvd_prime hp).mp (by omega : 2 ∣ p) with h | h <;> omega
    apply tight_divisor even big
    rw [all _ (by omega) (by omega)]
    exact mem_filter.mpr ⟨mem_Ioc.mpr (by constructor <;> omega),hp⟩
  · intro h B _ le
    exact aligned_full h (by omega) hn

/-- The first prime missing from n supplies actual surviving mass. -/
theorem first_missing {n p : ℕ} (hp : p.Prime) (ne : ¬ p ∣ n)
    (small : aligned n (p-1)) (hn : p < n) :
    n-p ∈ live n ((p+1)/2) := by
  have big := hp.two_le
  have hi : n-p ∈ shell n ((p+1)/2) := shell_iff.mpr (by omega)
  refine mem_filter.mpr ⟨hi,mem_filter.mpr ⟨mem_Ico.mpr (by constructor <;> omega),
    Or.inr ?_⟩⟩
  intro q hq d
  by_contra! le
  by_cases eq : q = p
  · subst q
    have := dvd_add d (dvd_refl p)
    rw [Nat.sub_add_cancel hn.le] at this
    exact ne this
  have dv := Nat.dvd_sub (small q hq (by omega)) d
  rw [show n-(n-p) = p by omega] at dv
  exact eq (((Nat.dvd_prime hp).mp dv).resolve_left hq.ne_one)

theorem void_iff_aligned {n T : ℕ} (hn : 2*T+1 < n) :
    (∀ B : ℕ, 1 ≤ B → B ≤ T → live n B = ∅) ↔ aligned n (2*T) := by
  constructor
  · intro all
    have aux : ∀ p : ℕ, p ≤ 2*T → p.Prime → p ∣ n := by
      intro p
      induction p using Nat.strong_induction_on with
      | h p ih =>
        intro le hp
        by_contra ne
        have small : aligned n (p-1) := by
          intro q hq lq
          have := hp.two_le
          exact ih q (by omega) (by omega) hq
        have hit := first_missing hp ne small (by omega)
        have := hp.two_le
        rw [all _ (by omega) (by omega)] at hit
        exact notMem_empty _ hit
    exact fun p hp le => aux p le hp
  · intro h B hb le
    exact aligned_empty h hb (by omega) hn

end
end Erdos460.Quotient
#print axioms Erdos460.Quotient.occupied_iff
#print axioms Erdos460.Quotient.shell_balance
#print axioms Erdos460.Quotient.quotient_exclusion
#print axioms Erdos460.Quotient.incompatible_pair
#print axioms Erdos460.Quotient.eligible_bound
#print axioms Erdos460.Quotient.aligned_empty
#print axioms Erdos460.Quotient.aligned_full
#print axioms Erdos460.Quotient.simultaneous_equality
#print axioms Erdos460.Quotient.tight_divisor
#print axioms Erdos460.Quotient.full_iff_aligned
#print axioms Erdos460.Quotient.first_missing
#print axioms Erdos460.Quotient.void_iff_aligned
