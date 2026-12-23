/-
Copyright 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import research.ActualPacketDelay
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Data.Nat.GCD.BigOperators

open Finset
namespace Erdos460.ActualPacketDelay
open Erdos460.Acquisition

theorem squareMod_iff (p m : ℕ) [NeZero p] :
    SquareMod p m ↔ IsSquare (m : ZMod p) := by
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨(x:ZMod p),?_⟩
    have hh := (ZMod.natCast_eq_natCast_iff (x*x) m p).mpr hx
    simpa using hh.symm
  · rintro ⟨x,hx⟩
    refine ⟨x.val,?_⟩
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    simpa only [ZMod.natCast_zmod_val] using hx.symm

theorem two_nonsquare {p : ℕ} (hp : Nat.Prime p) (h8 : p%8=5) :
    ¬SquareMod p 2 := by
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  rw [squareMod_iff]
  norm_cast
  rw [ZMod.exists_sq_eq_two_iff (by omega : p≠2)]
  omega

theorem square_reverse {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hpq : p≠q) (hp4 : p%4=1) (hq2 : q≠2) (h : SquareMod q p) :
    SquareMod p q := by
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  let _ : Fact (Nat.Prime q) := ⟨hq⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let _ : NeZero q := ⟨hq.ne_zero⟩
  have hqleg := (legendreSym.eq_one_iff' q (ZMod.prime_ne_zero q p hpq.symm)).mpr ((squareMod_iff q p).mp h)
  rw [legendreSym.quadratic_reciprocity_one_mod_four hp4 hq2] at hqleg
  exact (squareMod_iff p q).mpr ((legendreSym.eq_one_iff' p (ZMod.prime_ne_zero p q hpq)).mp hqleg)

theorem extend_packet_above (P : Finset ℕ) (hP : Packet P) (L : ℕ) :
    ∃ p, L<p ∧ p∉P ∧ Packet (insert p P) := by
  classical
  let M := ∏ q∈P,q
  have hM : 0<M := prod_pos (fun q hq => (hP.primes q hq).1.pos)
  have h2M : Nat.Coprime 2 M := by
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    have hq' := (hP.primes q hq).1
    apply ((by decide : Nat.Prime 2).coprime_iff_not_dvd).mpr
    intro hd
    rcases hq'.eq_one_or_self_of_dvd 2 hd with h | h
    · omega
    · have := (hP.primes q hq).2; omega
  have hMod : M%2=1 := by
    have hn := ((by decide : Nat.Prime 2).coprime_iff_not_dvd).mp h2M
    rw [Nat.dvd_iff_mod_eq_zero] at hn
    omega
  let a := 1+4*M
  have haM : a.Coprime M := (Nat.coprime_add_mul_right_left 1 M 4).mpr (Nat.coprime_one_left _)
  have ha2 : a.Coprime 2 := by
    apply Nat.Coprime.symm
    apply ((by decide : Nat.Prime 2).coprime_iff_not_dvd).mpr
    rw [Nat.dvd_iff_mod_eq_zero]
    dsimp [a]; omega
  have ha8 : a.Coprime 8 := ha2.pow_right 3
  obtain ⟨p,hpgt,hp,hpmod⟩ := Nat.forall_exists_prime_gt_and_modEq (M+L+4)
    (q:=8*M) (a:=a) (by omega) (ha8.mul_right haM)
  have hp8 : p%8=5 := by
    have h := hpmod.of_dvd (dvd_mul_right 8 M)
    change p%8 = a%8 at h
    rw [h]
    dsimp [a]
    omega
  have hp4 : p%4=1 := by omega
  have hp3 : 3<p := by omega
  have hnot : p∉P := by
    intro h
    have hle : p≤M := Nat.le_of_dvd hM (dvd_prod_of_mem id h)
    omega
  have sqNew (q : ℕ) (hq : q∈P) : SquareMod q p := by
    have hqM : q∣M := dvd_prod_of_mem id hq
    have hq8M := dvd_mul_of_dvd_right hqM 8
    have hh := hpmod.of_dvd hq8M
    have h1 : a ≡ 1 [MOD q] := by
      unfold Nat.ModEq
      dsimp [a]
      rw [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd hqM]
      simp
    exact ⟨1,by simpa using (hh.trans h1).symm⟩
  refine ⟨p,by omega,hnot,⟨?_,?_,?_⟩⟩
  · intro q hq
    rcases mem_insert.mp hq with rfl|h
    · exact ⟨hp,hp3⟩
    · exact hP.primes q h
  · intro q hq r hr
    rcases mem_insert.mp hq with hqeq|hqP
    · subst q
      rcases mem_insert.mp hr with hreq|hrP
      · subst r
        exact ⟨0, by simp [Nat.ModEq]⟩
      · exact square_reverse hp (hP.primes r hrP).1 (by intro he; exact hnot (he.symm ▸ hrP))
          hp4 (by have := (hP.primes r hrP).2; omega) (sqNew r hrP)
    · rcases mem_insert.mp hr with hreq|hrP
      · subst r
        exact sqNew q hqP
      · exact hP.square q hqP r hrP
  · intro q hq
    rcases mem_insert.mp hq with rfl|hq
    · exact two_nonsquare hp hp8
    · exact hP.two q hq

theorem extend_packet (P : Finset ℕ) (hP : Packet P) :
    ∃ p, p∉P ∧ Packet (insert p P) := by
  obtain ⟨p,_,hp,hnew⟩ := extend_packet_above P hP 0
  exact ⟨p,hp,hnew⟩

theorem packet_card_above (k L : ℕ) : ∃ P : Finset ℕ,
    P.card=k ∧ Packet P ∧ ∀ p∈P, L<p := by
  induction k with
  | zero => exact ⟨∅,by simp,⟨by simp,by simp,by simp⟩,by simp⟩
  | succ k ih =>
    obtain ⟨P,hcard,hpacket,habove⟩ := ih
    obtain ⟨p,hpL,hp,hnew⟩ := extend_packet_above P hpacket L
    refine ⟨insert p P,by rw [card_insert_of_notMem hp,hcard],hnew,?_⟩
    intro q hq
    rcases mem_insert.mp hq with rfl|hq
    · exact hpL
    · exact habove q hq

theorem packet_card_exists (k : ℕ) : ∃ P : Finset ℕ, P.card=k ∧ Packet P := by
  induction k with
  | zero => exact ⟨∅,by simp,⟨by simp,by simp,by simp⟩⟩
  | succ k ih =>
    obtain ⟨P,hP,hpacket⟩ := ih
    obtain ⟨p,hp,hnew⟩ := extend_packet P hpacket
    exact ⟨insert p P,by rw [card_insert_of_notMem hp,hP],hnew⟩

/-- Arbitrarily many *fixed* prime labels have genuine owners that can
all be forced past any prescribed cutoff, at a single integer endpoint. -/
theorem arbitrarily_large_delayed_packet (k : ℕ) :
    ∃ P : Finset ℕ, P.card=k ∧ (∀ p∈P, Nat.Prime p) ∧
      ∀ B, ∃ n, B<n ∧
        ∀ p∈P, B<owner n (selected n) p ∧ owner n (selected n) p≤n-p := by
  obtain ⟨P,hP,hpacket⟩ := packet_card_exists k
  exact ⟨P,hP,fun p hp => (hpacket.primes p hp).1,delay_packet P hpacket⟩


/-- Even the ratio to the true owner can be made arbitrarily large for
every label of one fixed finite packet, all at the same endpoint. -/
theorem actual_owner_ratio_packets (k : ℕ) :
    ∃ P : Finset ℕ, P.card=k ∧ (∀ p∈P,Nat.Prime p) ∧
      ∀ K, ∃ n, ∀ p∈P, p≤n ∧
        K*p < owner n (selected n) p ∧ owner n (selected n) p≤n-p := by
  obtain ⟨P,hcard,hq,hdelay⟩ := arbitrarily_large_delayed_packet k
  refine ⟨P,hcard,hq,?_⟩
  intro K
  obtain ⟨n,hn,hown⟩ := hdelay (K*(∑ p∈P,p))
  refine ⟨n,?_⟩
  intro p hp
  have hsum : p≤∑ q∈P,q := single_le_sum (fun q _ => Nat.zero_le q) hp
  have hlt := (Nat.mul_le_mul_left K hsum).trans_lt (hown p hp).1
  have hdeadline := (hown p hp).2
  exact ⟨by omega,hlt,hdeadline⟩

/-- This is a falsifier of a uniform owner/prime price estimate on real
greedy schedules; it does not falsify either of the divergence questions. -/
theorem no_uniform_actual_owner_ratio :
    ¬ ∃ K : ℕ, ∀ n p, Nat.Prime p → p≤n →
      owner n (selected n) p ≤ K*p := by
  rintro ⟨K,hK⟩
  obtain ⟨P,hcard,hprime,hratio⟩ := actual_owner_ratio_packets 1
  obtain ⟨p,hp⟩ := card_pos.mp (by omega : 0<P.card)
  obtain ⟨n,hn⟩ := hratio K
  have h := hn p hp
  exact (not_lt_of_ge (hK n p (hprime p hp) h.1)) h.2.1

/-- Concrete packet, independently checked without relying on existence. -/
theorem concrete_packet : Packet ({5,29,109}:Finset ℕ) := by
  constructor
  · intro p hp
    simp at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp q hq
    simp at hp hq
    rcases hp with rfl|rfl|rfl <;> rcases hq with rfl|rfl|rfl
    · exact ⟨0, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨11, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨14, by decide⟩
    · exact ⟨21, by decide⟩
    · exact ⟨47, by decide⟩
    · exact ⟨0, by decide⟩
  · intro p hp
    simp at hp
    rcases hp with rfl|rfl|rfl
    · exact two_nonsquare (by decide) (by decide)
    · exact two_nonsquare (by decide) (by decide)
    · exact two_nonsquare (by decide) (by decide)

/-- Removing the nonsquare obstruction invalidates the packet certificate. -/
theorem seven_not_packet : ¬Packet ({7}:Finset ℕ) := by
  intro h
  exact h.two 7 (by simp) ⟨3, by decide⟩

#print axioms concrete_packet
#print axioms seven_not_packet
#print axioms actual_owner_ratio_packets
#print axioms no_uniform_actual_owner_ratio
#print axioms packet_card_above
#print axioms packet_card_exists
#print axioms arbitrarily_large_delayed_packet
end Erdos460.ActualPacketDelay
