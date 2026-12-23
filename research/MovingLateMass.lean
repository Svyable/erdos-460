/-
Copyright 2026 Sven Hardy Benson.
Released under the MIT license as described in the file LICENSE.
-/
import research.AcquisitionFixedPoint
import Mathlib.Tactic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
open Finset
namespace Erdos460.MovingLate
open Erdos460.Acquisition
noncomputable section
open Classical

/-- The half-endpoint m means n=2m+1; the half-offset b means a=2b+1.
A large prime of m-b is a late label of n-a, but a itself is rejected
by the genuine selected offset one. -/
def slot (N b p j : ℕ) : ℕ := b+((N-b)/p+j+1)*p

lemma slot_mem {N b p j : ℕ} (hb : b≤N) (hp : 0<p) (hj : j<N/p) :
    slot N b p j∈Ioc N (2*N) := by
  have h1 := Nat.mod_add_div (N-b) p
  rw [mul_comm p] at h1
  have h2 := Nat.mod_lt (N-b) hp
  have h3 := Nat.div_mul_le_self (N-b) p
  have h4 := Nat.div_mul_le_self N p
  have h5 := Nat.mul_le_mul_right p (show j+1≤N/p by omega)
  have h7 := Nat.mul_le_mul_right p (show 1≤j+1 by omega)
  simp only [one_mul] at h7
  have h6 : (N-b)/p*p+(j+1)*p = ((N-b)/p+j+1)*p := by ring
  rw [mem_Ioc]
  unfold slot
  rw [← h6]
  omega

lemma slot_dvd (N b p j : ℕ) : p∣slot N b p j-b := by
  simp [slot]

lemma slot_inj {N b p : ℕ} (hp : 0<p) : Function.Injective (slot N b p) := by
  intro j k h
  unfold slot at h
  have h' := Nat.eq_of_mul_eq_mul_right hp (Nat.add_left_cancel h)
  omega

def slots (N b p : ℕ) : Finset ℕ := (range (N/p)).image (slot N b p)

lemma slots_card {N b p : ℕ} (hp : 0<p) : (slots N b p).card=N/p := by
  rw [slots,card_image_of_injective _ (slot_inj hp),card_range]

lemma large_prime_exclusive {m p q N : ℕ}
    (hm : 0<m) (hmN : m≤2*N) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hpN : 2*N<p*p) (hqN : 2*N<q*q) (hpd : p∣m) (hqd : q∣m) :
    p=q := by
  by_contra hne
  have hcop : Nat.Coprime p q := hp.coprime_iff_not_dvd.mpr (by
    intro h
    exact hne ((hq.eq_one_or_self_of_dvd p h).resolve_left hp.ne_one))
  have hmul := Nat.le_of_dvd hm (hcop.mul_dvd_of_dvd_of_dvd hpd hqd)
  rcases le_total p q with h|h
  · have h' := Nat.mul_le_mul_left p h
    omega
  · have h' := Nat.mul_le_mul_right q h
    omega

lemma slots_disjoint {N b p q : ℕ} (hb : b≤N) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hpN : 2*N<p*p) (hqN : 2*N<q*q) (hne : p≠q) :
    Disjoint (slots N b p) (slots N b q) := by
  rw [disjoint_left]
  intro m hm hn
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
  obtain ⟨k,hk,he⟩ := mem_image.mp hn
  have h1 := slot_mem hb hp.pos (mem_range.mp hj)
  have h2 := slot_dvd N b p j
  have h3 := slot_dvd N b q k
  rw [he] at h3
  exact hne (large_prime_exclusive (by have := (mem_Ioc.mp h1).1; omega)
      (by have := (mem_Ioc.mp h1).2; omega) hp hq hpN hqN h2 h3)

def railSet (N b : ℕ) (P : Finset ℕ) : Finset ℕ :=
  (Ioc N (2*N)).filter (fun m=>∃ p∈P,p∣m-b)

/-- Every odd offset sees at least the same number of distinct endpoints
regardless of its shift. This is not a sieve estimate. -/
theorem railSet_card_lower (N b : ℕ) (hb : b≤N) (P : Finset ℕ)
    (hP : ∀ p∈P,Nat.Prime p ∧ 2*N<p*p) :
    (∑ p∈P,N/p)≤(railSet N b P).card := by
  have hdis : (↑P : Set ℕ).PairwiseDisjoint (slots N b) := by
    intro p hp q hq hne
    exact slots_disjoint hb (hP p hp).1 (hP q hq).1 (hP p hp).2 (hP q hq).2 hne
  have hsub : P.biUnion (slots N b)⊆railSet N b P := by
    intro m hm
    obtain ⟨p,hp,hm'⟩ := mem_biUnion.mp hm
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hm'
    exact mem_filter.mpr ⟨slot_mem hb (hP p hp).1.pos (mem_range.mp hj),p,hp,slot_dvd N b p j⟩
  have h := card_le_card hsub
  rw [card_biUnion hdis] at h
  have he : (∑ p∈P,(slots N b p).card)=∑ p∈P,N/p :=
    sum_congr rfl (fun p hp=>slots_card (hP p hp).1.pos)
  rwa [he] at h

lemma selected_one {n : ℕ} (hn : 1<n) : selected n 1 := by
  apply (selected_greedy n 1).mpr
  refine ⟨hn,?_⟩
  intro a ha _
  have he : a=0 := by omega
  subst a
  rw [Nat.sub_zero]
  have h : Nat.Coprime (n-1) (1+(n-1)) :=
    Nat.coprime_add_self_right.mpr (Nat.coprime_one_right _)
  rwa [Nat.add_comm,Nat.sub_add_cancel (by omega : 1≤n)] at h

/-- Exact actual rejection, not just membership in a rail. -/
theorem rejected_late_of_large_prime {N m b p : ℕ}
    (hm : m∈Ioc N (2*N)) (hb : 0<b)
    (ha : (2*b+1)*(2*b+1)≤N) (_hp : Nat.Prime p)
    (hbig : 2*N<p*p) (hd : p∣m-b) :
    (2*b+1)<2*m+1 ∧ (2*b+1)<p ∧ p∣(2*m+1)-(2*b+1) ∧
      ¬selected (2*m+1) (2*b+1) := by
  have hN := (mem_Ioc.mp hm).1
  have hbN : b<N := by nlinarith
  have hlt : 2*b+1<p := by
    by_contra! h
    have h' := Nat.mul_le_mul h h
    omega
  have hd' : p∣(2*m+1)-(2*b+1) := by
    rw [show (2*m+1)-(2*b+1)=2*(m-b) by omega]
    exact dvd_mul_of_dvd_right hd _
  refine ⟨by omega,hlt,hd',?_⟩
  intro hs
  have hc := greedy_pairwise (selected_greedy (2*m+1)) hs (selected_one (by omega)) (by omega)
  exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2)
    (by rw [show 2*m+1-(2*b+1)=2*(m-b) by omega]; exact dvd_mul_right _ _)
    (by rw [show 2*m+1-1=2*m by omega]; exact dvd_mul_right _ _) hc

def lateMass (P B : Finset ℕ) (m : ℕ) : ℝ :=
  ∑ b∈B,if ∃ p∈P,p∣m-b then 1/(2*(b:ℝ)+1) else 0

theorem late_mass_average (N : ℕ) (P B : Finset ℕ)
    (hP : ∀ p∈P,Nat.Prime p ∧ 2*N<p*p)
    (hB : ∀ b∈B,b≤N) :
    ((∑ p∈P,N/p : ℕ):ℝ)*(∑ b∈B,1/(2*(b:ℝ)+1))≤
      ∑ m∈Ioc N (2*N),lateMass P B m := by
  unfold lateMass
  rw [Finset.sum_comm,Finset.mul_sum]
  apply sum_le_sum
  intro b hb
  rw [← sum_filter]
  change _≤∑ _∈railSet N b P,1/(2*(b:ℝ)+1)
  rw [sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast railSet_card_lower N b (hB b hb) P hP

theorem actual_late_mass_average (N : ℕ) (P B : Finset ℕ)
    (hP : ∀ p∈P,Nat.Prime p ∧ 2*N<p*p)
    (hB : ∀ b∈B,0<b ∧ (2*b+1)*(2*b+1)≤N) :
    ((∑ p∈P,N/p : ℕ):ℝ)*(∑ b∈B,1/(2*(b:ℝ)+1))≤
      ∑ m∈Ioc N (2*N), ∑ b∈B,
        if ∃ p∈P,(2*b+1)<p ∧ p∣(2*m+1)-(2*b+1) ∧
            ¬selected (2*m+1) (2*b+1)
        then 1/(2*(b:ℝ)+1) else 0 := by
  refine (late_mass_average N P B hP (by intro b hb; have := (hB b hb).2; nlinarith)).trans ?_
  apply sum_le_sum
  intro m hm
  unfold lateMass
  apply sum_le_sum
  intro b hb
  split_ifs with h h'
  · rfl
  · obtain ⟨p,hp,hd⟩ := h
    have h := rejected_late_of_large_prime hm (hB b hb).1 (hB b hb).2
      (hP p hp).1 (hP p hp).2 hd
    exact False.elim (h' ⟨p,hp,h.2⟩)
  · positivity
  · rfl

#print axioms railSet_card_lower
#print axioms rejected_late_of_large_prime
#print axioms late_mass_average
#print axioms actual_late_mass_average
end
end Erdos460.MovingLate
