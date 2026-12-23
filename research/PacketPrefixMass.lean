/-
Copyright 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import research.PacketPrefix
import research.ExceptionPincer

open Finset
namespace Erdos460.ActualPacketDelay
open Erdos460.Acquisition

theorem shifted_smooth_bound (P : Finset ℕ) (B : ℕ) (hB : 2≤B)
    (hpr : ∀ p∈P,Nat.Prime p) :
    (∑ m∈smoothBox P B, (1:ℝ)/(m+1:ℕ)) ≤
      (∏ p∈P, (p:ℝ)/((p:ℝ)-1)) - 1/2 := by
  classical
  let S := smoothBox P B
  have h1 : 1∈S := by
    apply mem_filter.mpr
    refine ⟨mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
    intro p hp hd
    exact False.elim (hp.ne_one (Nat.dvd_one.mp hd))
  have hs : (∑ m∈S.erase 1, (1:ℝ)/(m+1:ℕ)) ≤ ∑ m∈S.erase 1, (1:ℝ)/m := by
    apply sum_le_sum
    intro m hm
    have hm' : 1 ≤ m := (mem_Icc.mp (mem_filter.mp (mem_erase.mp hm).2).1).1
    push_cast
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hleft := sum_erase_add (s:=S) (f:=fun m : ℕ => (1:ℝ)/(m+1:ℕ)) h1
  have hright := sum_erase_add (s:=S) (f:=fun m : ℕ => (1:ℝ)/m) h1
  norm_num at hleft hright
  have hEuler := Erdos460.ExceptionPincer.smooth_bill_euler P (B-1) hpr
  change (∑ m∈S,(1:ℝ)/m) ≤ _ at hEuler
  change (∑ m∈S,(1:ℝ)/(m+1:ℕ)) ≤ _
  simp only [Nat.cast_add,Nat.cast_one,one_div] at hs hEuler ⊢
  linarith

theorem packet_mass_bound {P : Finset ℕ} (hP : Packet P)
    {n B : ℕ} (hB : 2≤B) (hn : B<n) (hn1 : 1<n)
    (hmod : ∀ p∈P, n ≡ 3 [MOD p])
    (ho : ∀ q, Nat.Prime q → q≤B → q∉P → n ≡ 1 [MOD q]) :
    prefixWeight n B ≤ 1/2 + ∏ p∈P,(p:ℝ)/((p:ℝ)-1) := by
  rw [exact_prefix_weight (by omega) (one_selected hn1)
    (fun a ha haB => (exact_packet_prefix hP hn hn1 hmod ho a ha haB).1)]
  linarith [shifted_smooth_bound P B hB (fun p hp => (hP.primes p hp).1)]

theorem packet_product_bound {P : Finset ℕ} {k L : ℕ} (hL : 0<L)
    (hk : P.card=k) (hP : ∀ p∈P,L<p) :
    (∏ p∈P, (p:ℝ)/((p:ℝ)-1)) ≤ (1+(1:ℝ)/L)^k := by
  classical
  have h : (∏ p∈P,(p:ℝ)/((p:ℝ)-1)) ≤ ∏ _p∈P, (1+(1:ℝ)/L) := by
    apply prod_le_prod₀
    · intro p hp
      have hh : (1:ℝ) < (p:ℝ) := by exact_mod_cast (show 1 < p by have := hP p hp; omega)
      positivity
    · intro p hp
      have hl : (L:ℝ) ≤ (p:ℝ)-1 := by
        have hn : L+1≤p := by have := hP p hp; omega
        exact le_sub_iff_add_le.mpr (by exact_mod_cast hn)
      have hLreal : 0 < (L:ℝ) := by exact_mod_cast hL
      have hpos : 0<(p:ℝ)-1 := lt_of_lt_of_le hLreal hl
      calc
        _ = 1 + 1/((p:ℝ)-1) := by field_simp; ring
        _ ≤ _ := add_le_add_right (one_div_le_one_div_of_le (by positivity) hl) _
  simpa [hk] using h

/-- Fixed arbitrarily large prime packets with arbitrarily small prefix
excess over 3/2; every accepted offset after one is cutoff-superrough,
and every packet owner is delayed past the same cutoff. -/
theorem fixed_packet_small_prefix (k L : ℕ) (hL : 0<L) :
    ∃ P : Finset ℕ, P.card=k ∧ (∀ p∈P, L<p ∧ Nat.Prime p) ∧
      ∀ B, 2≤B → ∃ n, B<n ∧
        prefixWeight n B ≤ 1/2+(1+(1:ℝ)/L)^k ∧
        roughPrefixWeight n B = prefixWeight n B ∧
        (∏ q∈((range (B+1)).filter (fun q => q.Prime ∧ q∉P)),q) ∣ n-1 ∧
        (∀ p∈P, B<owner n (selected n) p ∧ owner n (selected n) p≤n-p) ∧
        (∀ a, 1<a → a≤B → selected n a → ∀ q, Nat.Prime q → q∣n-a → B<q) := by
  obtain ⟨P,hcard,hpacket,hlarge⟩ := packet_card_above k L
  refine ⟨P,hcard,fun p hp => ⟨hlarge p hp,(hpacket.primes p hp).1⟩,?_⟩
  intro B hB
  obtain ⟨n,hn,hn1,hmod,hother⟩ := packet_endpoint P hpacket B
  have hmod' : ∀ p∈P,n ≡ 3 [MOD p] := fun p hp => (hmod p hp).2
  have hsuper := fun a ha haB hs => (exact_packet_prefix hpacket hn hn1 hmod' hother a ha haB).2 hs
  refine ⟨n,hn,?_,rough_prefix_eq_full hsuper,(packet_height_cost P B n hn1 hother).1,?_,hsuper⟩
  · exact (packet_mass_bound hpacket hB hn hn1 hmod' hother).trans
      (by linarith [packet_product_bound hL hcard hlarge])
  · intro p hp
    have hprime := corePrime (hpacket.primes p hp).1
    refine ⟨?_,prime_deadline (greedy_to_schedule (selected_greedy n)) hprime (hmod p hp).1⟩
    by_contra! hown
    obtain ⟨hs,hd⟩ := (owner_spec (selected_greedy n) hprime (by omega)).mp rfl
    exact target_rejected hpacket hn hn1 hown hp hmod' hother hd hs

#print axioms packet_mass_bound
#print axioms fixed_packet_small_prefix
end Erdos460.ActualPacketDelay
