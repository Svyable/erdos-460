import PrimeReuseCore
import SupportDeadlines

/-! Connect the chronological cofactor corridor to the actual Legal relation
and to rows surviving complete-neighborhood prime deletion. No lower bound
for the surviving mass or for corridor length is assumed or concluded. -/
namespace Erdos460.SupportReuseBridge
open Erdos460.Acquisition Erdos460.SeedRetirement Erdos460.OwnerCuts
open Erdos460.PrimeReuseCore Erdos460.SupportDeadlines

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Exact old Legal rows supply the earlier acquisition and arithmetic
factorization. The multiplier need not have entirely future prime support. -/
theorem legal_prime_corridor {n Z sep H : Nat} {tau : Nat → Nat}
    {r : Row} {q : Nat} (h : Ledger n tau)
    (hj : r.2 < n/r.1) (ha : hit n r.1 r.2 < n)
    (hl : Legal n Z sep tau r q)
    (hcorridor : ∀ j, 0 < j → j < H →
      ∃ p, Prime p ∧ p ∣ (n-hit n r.1 r.2)/q+j ∧
        hit n r.1 r.2 ≤ tau p) :
    tau q + H*q ≤ hit n r.1 r.2 := by
  obtain ⟨hq,_hne,hqc,_hZ,_hpositive,ht,_hsep⟩ := hl
  have hdiv : q ∣ n-hit n r.1 r.2 := by
    rw [hit_factor hj]
    exact Nat.dvd_trans hqc ⟨r.1,Nat.mul_comm r.1 (cofactor n r.1 r.2)⟩
  exact acquired_prime_corridor h ha hq (Nat.mul_div_cancel' hdiv).symm
    ht (Nat.le_refl _) hcorridor

/-- Every legal label of a surviving row is both unprocessed by the peel
and subject to the genuine chronological corridor deadline. The unchanged
complete Legal graph is required; owner equality is not label equality. -/
theorem surviving_core_corridor {n Z sep H K : Nat} {tau : Nat → Nat}
    {edge : Row → Nat → Bool} {rows : List Row} {qs : List Nat}
    {rest : List Row} {r : Row} {q : Nat}
    (h : Ledger n tau) (hpeel : Peel edge K rows qs rest)
    (hcomplete : ∀ s ∈ rows, ∀ p, edge s p = true ↔ Legal n Z sep tau s p)
    (hr : r ∈ rest) (hj : r.2 < n/r.1) (ha : hit n r.1 r.2 < n)
    (hl : Legal n Z sep tau r q)
    (hcorridor : ∀ j, 0 < j → j < H →
      ∃ p, Prime p ∧ p ∣ (n-hit n r.1 r.2)/q+j ∧
        hit n r.1 r.2 ≤ tau p) :
    q ∉ qs ∧ tau q + H*q ≤ hit n r.1 r.2 := by
  refine ⟨?_,legal_prime_corridor h hj ha hl hcorridor⟩
  intro hin
  have hfalse := peel_avoids hpeel q hin r hr
  have htrue := (hcomplete r (peel_subset hpeel r hr) q).mpr hl
  rw [hfalse] at htrue
  contradiction

def offsets33 (a : Nat) : Prop :=
  a=0 ∨ a=1 ∨ a=2 ∨ a=4 ∨ a=8 ∨ a=10 ∨ a=14 ∨
  a=16 ∨ a=20 ∨ a=26 ∨ a=32

instance : DecidablePred offsets33 := fun a => by unfold offsets33; infer_instance

theorem greedy33 : Greedy 33 offsets33 := by
  apply greedy_of_finite_check
  · intro d hd hs
    simp only [offsets33] at hs
    omega
  · decide

noncomputable def tau33 : Nat → Nat := owner 33 offsets33

theorem tau33_two : tau33 2 = 1 :=
  (owner_spec greedy33 prime2 (by decide : 1 < 33)).mpr ⟨by decide,by decide⟩

theorem tau33_five : tau33 5 = 8 :=
  (owner_spec greedy33 prime5 (by decide : 8 < 33)).mpr ⟨by decide,by decide⟩

theorem legal33 : Legal 33 1 1 tau33 (7,0) 2 := by
  refine ⟨prime2,by decide,by decide,by decide,?_,?_,by decide⟩
  · have := tau33_two; omega
  · change tau33 2 < 5
    have := tau33_two
    omega

/-- Genuine n33 control: the d14 multiplier contains the already acquired
prime2, so the earlier all-future hypothesis is false. Nevertheless the
intermediate cofactor15 contains future prime5, giving two full periods. -/
theorem legal33_strict_extension :
    Legal 33 1 1 tau33 (7,0) 2 ∧ ¬ LateSupport tau33 5 14 ∧
      tau33 2 + 2*2 = hit 33 7 0 := by
  refine ⟨legal33,?_,?_⟩
  · intro hh
    have ht := hh 2 prime2 (by decide : 2 ∣ 14)
    have := tau33_two
    omega
  · change tau33 2 + 4 = 5
    have := tau33_two
    omega

/-- The reusable adapter is actually applied to that complete genuine scan. -/
theorem legal33_corridor_application : tau33 2 + 2*2 ≤ hit 33 7 0 := by
  have hledger : Ledger 33 tau33 :=
    schedule_to_ledger (greedy_to_schedule greedy33)
  apply legal_prime_corridor hledger (by decide) (by decide) legal33
  intro j hj hjR
  have he : j = 1 := by omega
  subst j
  refine ⟨5,prime5,by decide,?_⟩
  change 5 ≤ tau33 5
  have := tau33_five
  omega

noncomputable def tau13 : Nat → Nat := owner 13 offsets13

/-- Actual Legal row (5,0) at n13 falsifies a free second period. Both
prime factors of the intermediate cofactor6 were acquired at offset1;
the necessary future-prime corridor premise is genuinely absent. -/
theorem legal13_no_free_second_period :
    Legal 13 1 1 tau13 (5,0) 2 ∧ tau13 5 = 8 ∧
      ¬ (tau13 2 + 2*2 ≤ hit 13 5 0) ∧
      ¬ (∃ p, Prime p ∧ p ∣ 6 ∧ 3 ≤ tau13 p) := by
  have h2 : tau13 2 = 1 :=
    (owner_spec greedy13 prime2 (by decide : 1 < 13)).mpr ⟨by decide,by decide⟩
  have h3 : tau13 3 = 1 :=
    (owner_spec greedy13 prime3 (by decide : 1 < 13)).mpr ⟨by decide,by decide⟩
  have h5 : tau13 5 = 8 :=
    (owner_spec greedy13 prime5 (by decide : 8 < 13)).mpr ⟨by decide,by decide⟩
  have hl : Legal 13 1 1 tau13 (5,0) 2 := by
    refine ⟨prime2,by decide,by decide,by decide,?_,?_,by decide⟩
    · omega
    · change tau13 2 < 3
      omega
  refine ⟨hl,h5,?_,?_⟩
  · change ¬ (tau13 2 + 4 ≤ 3)
    omega
  · rintro ⟨p,hp,hp6,ht⟩
    by_cases he : p = 2
    · subst p
      omega
    · have hp3 : p ∣ 3 :=
        (prime_coprime_ne hp prime2 he).dvd_of_dvd_mul_left hp6
      have he3 : p = 3 := (prime3.2 p hp3).resolve_left (by have := hp.1; omega)
      subst p
      omega

#print axioms legal_prime_corridor
#print axioms surviving_core_corridor
#print axioms greedy33
#print axioms legal33
#print axioms legal33_strict_extension
#print axioms legal33_corridor_application
#print axioms legal13_no_free_second_period

end Erdos460.SupportReuseBridge
