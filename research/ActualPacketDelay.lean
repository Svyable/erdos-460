/-
Copyright 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Tactic
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Prime.Basic
import research.AcquisitionFixedPoint

open Finset
namespace Erdos460.ActualPacketDelay
open Erdos460.Acquisition

def SquareMod (p m : ℕ) : Prop := ∃ x : ℕ, x*x ≡ m [MOD p]

/-- The prime labels are pairwise squares in each other's residue field,
but two is a nonsquare at every label. -/
structure Packet (P : Finset ℕ) : Prop where
  primes : ∀ p∈P, Nat.Prime p ∧ 3<p
  square : ∀ p∈P, ∀ q∈P, SquareMod p q
  two : ∀ p∈P, ¬SquareMod p 2

theorem corePrime {p : ℕ} (h : Nat.Prime p) : Acquisition.Prime p :=
  ⟨h.one_lt,fun d hd => h.eq_one_or_self_of_dvd d hd⟩

theorem square_mul {p a b : ℕ} (ha : SquareMod p a) (hb : SquareMod p b) :
    SquareMod p (a*b) := by
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy⟩ := hb
  exact ⟨x*y,by simpa only [mul_mul_mul_comm x y x y] using hx.mul hy⟩

theorem smooth_square {P : Finset ℕ} (hP : Packet P) {p : ℕ} (hp : p∈P)
    (m : ℕ) (hm : 0<m)
    (hs : ∀ q, Nat.Prime q → q∣m → q∈P) : SquareMod p m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h1 : m=1
    · subst m; exact ⟨1,by simpa using (Nat.ModEq.refl 1 : 1 ≡ 1 [MOD p])⟩
    · let q := m.minFac
      have hq : Nat.Prime q := Nat.minFac_prime h1
      have hd : q∣m := Nat.minFac_dvd m
      obtain ⟨k,hk⟩ := hd
      have hkpos : 0<k := by
        by_contra! hh
        have hk0 : k=0 := by omega
        rw [hk0,Nat.mul_zero] at hk
        omega
      have hlt : k<m := by
        rw [hk]
        calc
          k = 1*k := by simp
          _ < q*k := Nat.mul_lt_mul_of_pos_right hq.one_lt hkpos
      have hkm : k∣m := by rw [hk]; exact dvd_mul_left k q
      have hqs : q∈P := hs q hq (by rw [hk]; exact dvd_mul_right q k)
      have hks := ih k hlt hkpos (fun l hl hld => hs l hl (dvd_trans hld hkm))
      rw [hk]
      exact square_mul (hP.square p hp q hqs) hks

theorem outside_factor {P : Finset ℕ} (hP : Packet P) {p a : ℕ} (hp : p∈P)
    (ha : a ≡ 3 [MOD p]) :
    ∃ q, Nat.Prime q ∧ q∉P ∧ q∣a-1 := by
  have hp3 := (hP.primes p hp).2
  have ha3 : 3≤a := by
    by_contra! h
    unfold Nat.ModEq at ha
    rw [Nat.mod_eq_of_lt (by omega : a<p),Nat.mod_eq_of_lt hp3] at ha
    omega
  by_contra! hn
  have hs : SquareMod p (a-1) :=
    smooth_square hP hp (a-1) (by omega) (fun q hq hd => by
      by_contra hnot; exact hn q hq hnot hd)
  obtain ⟨x,hx⟩ := hs
  have hh : a-1 ≡ 2 [MOD p] := ha.sub (by omega) (by decide) (Nat.ModEq.refl 1)
  exact hP.two p hp ⟨x,hx.trans hh⟩

theorem one_selected {n : ℕ} (hn : 1<n) : selected n 1 := by
  apply (selected_greedy n 1).mpr
  refine ⟨hn,?_⟩
  intro a ha _
  have he : a=0 := by omega
  subst a
  rw [Nat.sub_zero]
  have h : Nat.Coprime (n-1) (1+(n-1)) := Nat.coprime_add_self_right.mpr (Nat.coprime_one_right _)
  rwa [Nat.add_comm,Nat.sub_add_cancel (by omega : 1≤n)] at h

/-- Actual chronological rejection at the same endpoint, not an arbitrary
single-rail model. Each target hit has an earlier owner at offset one. -/
theorem target_rejected {P : Finset ℕ} (hP : Packet P) {n B a p : ℕ}
    (hn : B<n) (hn1 : 1<n) (ha : a≤B) (hp : p∈P)
    (hmod : ∀ p∈P, n ≡ 3 [MOD p])
    (hother : ∀ q, Nat.Prime q → q≤B → q∉P → n ≡ 1 [MOD q])
    (hhit : p∣n-a) : ¬selected n a := by
  have hx : n ≡ a [MOD p] := by
    have hh := (Nat.modEq_zero_iff_dvd.mpr hhit).add (Nat.ModEq.refl a)
    simpa [Nat.sub_add_cancel (show a≤n by omega)] using hh
  obtain ⟨q,hq,hqP,hqa⟩ := outside_factor hP hp (hx.symm.trans (hmod p hp))
  have ha1 : 1<a := by
    have h3 := (hP.primes p hp).2
    have hh := hx.symm.trans (hmod p hp)
    by_contra! h
    unfold Nat.ModEq at hh
    rw [Nat.mod_eq_of_lt (by omega : a<p),Nat.mod_eq_of_lt h3] at hh
    omega
  have hql : q≤a-1 := Nat.le_of_dvd (by omega) hqa
  have hq1 : q∣n-1 := Nat.modEq_zero_iff_dvd.mp
    ((hother q hq (by omega) hqP).sub (by omega) (by omega) (Nat.ModEq.refl 1))
  have hqn : q∣n-a := by
    have hh := Nat.dvd_sub hq1 hqa
    rwa [show n-1-(a-1)=n-a by omega] at hh
  intro hs
  exact Nat.not_coprime_of_dvd_of_dvd hq.one_lt hqn hq1
    (greedy_pairwise (selected_greedy n) hs (one_selected hn1) (by omega))

/-- Expose the single CRT endpoint and every residue constraint, so
subsequent prefix theorems share the exact same integer. -/
theorem packet_endpoint (P : Finset ℕ) (hP : Packet P) (B : ℕ) :
    ∃ n, B<n ∧ 1<n ∧
      (∀ p∈P, p≤n ∧ n ≡ 3 [MOD p]) ∧
      (∀ q, Nat.Prime q → q≤B → q∉P → n ≡ 1 [MOD q]) := by
  classical
  let Q := ((range (B+2)).filter Nat.Prime) ∪ P
  have hQ : ∀ q∈Q, Nat.Prime q := by
    intro q hq
    rcases mem_union.mp hq with h | h
    · exact (mem_filter.mp h).2
    · exact (hP.primes q h).1
  have hpair : (↑Q : Set ℕ).Pairwise (Function.onFun Nat.Coprime id) := by
    intro p hp q hq hne
    apply (hQ p hp).coprime_iff_not_dvd.mpr
    intro hd
    rcases (hQ q hq).eq_one_or_self_of_dvd p hd with hh | hh
    · exact (hQ p hp).ne_one hh
    · exact hne hh
  let r := fun p : ℕ => if p∈P then 3 else 1
  let z := Nat.chineseRemainderOfFinset r id Q (fun q hq => (hQ q hq).ne_zero) hpair
  let M := ∏ q∈Q,q
  have hM : 0<M := prod_pos (fun q hq => (hQ q hq).pos)
  let n := z.val + (B+2)*M
  have hn : B<n := by dsimp [n]; nlinarith
  have hn1 : 1<n := by dsimp [n]; nlinarith
  have hm (q : ℕ) (hq : q∈Q) : n ≡ r q [MOD q] := by
    have hd : q∣M := dvd_prod_of_mem id hq
    have hd' : q∣(B+2)*M := dvd_mul_of_dvd_right hd _
    have hz := z.property q hq
    have hh := hz.add (Nat.modEq_zero_iff_dvd.mpr hd')
    simpa [n,id] using hh
  have h1 : ∀ p∈P, n ≡ 3 [MOD p] := by
    intro p hp
    simpa [r,hp] using hm p (mem_union_right _ hp)
  have h2 : ∀ q, Nat.Prime q → q≤B → q∉P → n ≡ 1 [MOD q] := by
    intro q hq hqB hqP
    have hh : q∈Q := mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega),hq⟩)
    simpa [r,hqP] using hm q hh
  refine ⟨n,hn,hn1,?_,h2⟩
  intro p hp
  have hpM : p≤M := Nat.le_of_dvd hM (dvd_prod_of_mem id (mem_union_right _ hp))
  exact ⟨by dsimp [n]; nlinarith,h1 p hp⟩

/-- For every finite packet and cutoff all target primes remain
unacquired in the actual greedy prefix of a single endpoint. -/
theorem delay_packet (P : Finset ℕ) (hP : Packet P) (B : ℕ) :
    ∃ n, B<n ∧ ∀ p∈P, B<owner n (selected n) p ∧ owner n (selected n) p≤n-p := by
  obtain ⟨n,hn,hn1,h1,h2⟩ := packet_endpoint P hP B
  refine ⟨n,hn,?_⟩
  intro p hp
  have hp' := (hP.primes p hp).1
  have hpn := (h1 p hp).1
  refine ⟨?_,prime_deadline (greedy_to_schedule (selected_greedy n)) (corePrime hp') hpn⟩
  by_contra! hown
  obtain ⟨hs,hdiv⟩ := (owner_spec (selected_greedy n) (corePrime hp') (by omega)).mp rfl
  exact target_rejected hP hn hn1 hown hp (fun q hq => (h1 q hq).2) h2 hdiv hs

#print axioms packet_endpoint
#print axioms delay_packet
end Erdos460.ActualPacketDelay
