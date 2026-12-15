import SeedRetirement

set_option warningAsError true
set_option maxHeartbeats 1000000

namespace Erdos460.OwnerQuotientRows
open Erdos460.Acquisition Erdos460.SeedRetirement

/-- Exact arithmetic carrier of a first-window row blocked after an owner.
The denominator belongs to the owner mark n-b. Positive quotient excludes
an endpoint row, and positive remainder excludes an owner self-hit. -/
theorem row_parameters {n b p q J j : Nat}
    (hp : 0 < p) (hq : 0 < q) (hb : b ≤ n)
    (hJq : J ≤ q) (hM : q ∣ n-b)
    (hjJ : j < J) (hjn : j < n/p)
    (hbd : b < hit n p j) (hqc : q ∣ cofactor n p j) :
    0 < ((n-b)/q)/p ∧ 0 < ((n-b)/q)%p ∧
      hit n p j = b+q*(((n-b)/q)%p) ∧
      b+q*(((n-b)/q)%p) < J*p := by
  have hn := Nat.mod_add_div n p
  have hmul := Nat.mul_lt_mul_of_pos_right hjn hp
  have hdn : hit n p j < n := by
    unfold hit
    rw [Nat.mul_comm p (n/p)] at hn
    omega
  have hr := Nat.mod_lt n hp
  have hjmul := Nat.mul_le_mul_right p (show j+1 ≤ J by omega)
  rw [Nat.add_mul, Nat.one_mul] at hjmul
  have hdJ : hit n p j < J*p := by unfold hit; omega
  have hnd : q ∣ n-hit n p j := by
    rw [hit_factor hjn]
    exact Nat.dvd_mul_left_of_dvd hqc p
  have hgap : q ∣ hit n p j-b := by
    have hh := Nat.dvd_sub hM hnd
    rwa [show n-b-(n-hit n p j) = hit n p j-b by omega] at hh
  obtain ⟨ell,hell⟩ := hgap
  obtain ⟨k,hk⟩ := hqc
  have hkpos : 0 < k := by
    by_cases he : k=0
    · rw [he, Nat.mul_zero] at hk
      unfold cofactor at hk
      omega
    · omega
  have hellpos : 0 < ell := by
    by_cases he : ell=0
    · rw [he, Nat.mul_zero] at hell
      omega
    · omega
  have hellp : ell < p := by
    have hh : q*ell < q*p :=
      Nat.lt_of_lt_of_le (by omega : q*ell < J*p)
        (Nat.mul_le_mul_right p hJq)
    exact Nat.lt_of_mul_lt_mul_left hh
  have hfactor := hit_factor hjn
  rw [hk] at hfactor
  have hbalance : n-b = p*(q*k)+q*ell := by omega
  have hMeq : n-b = q*(ell+p*k) := by
    rw [hbalance, Nat.mul_add]
    ac_rfl
  have hm : (n-b)/q = ell+p*k := by
    rw [hMeq, Nat.mul_div_cancel_left _ hq]
  have hrem : ((n-b)/q)%p = ell := by
    rw [hm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hellp]
  have hquot : ((n-b)/q)/p = k := by
    rw [hm, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hellp, Nat.zero_add]
  rw [hrem,hquot]
  exact ⟨hkpos,hellpos,by omega,by omega⟩

theorem first_window_row_iff {n b p q J : Nat}
    (hp : 0 < p) (hq : 0 < q) (hb : b ≤ n)
    (hJq : J ≤ q) (hM : q ∣ n-b) :
    (∃ j : Nat, j < J ∧ j < n/p ∧ b < hit n p j ∧ q ∣ cofactor n p j) ↔
    (0 < ((n-b)/q)/p ∧ 0 < ((n-b)/q)%p ∧
      b+q*(((n-b)/q)%p) < J*p) := by
  constructor
  · rintro ⟨j,hjJ,hjn,hbd,hqc⟩
    obtain ⟨hk,hl,_hd,hW⟩ := row_parameters hp hq hb hJq hM hjJ hjn hbd hqc
    exact ⟨hk,hl,hW⟩
  · rintro ⟨hkpos,hellpos,hdJ⟩
    let m := (n-b)/q
    let ell := m%p
    let k := m/p
    let d := b+q*ell
    have hqm : q*m = n-b := by
      obtain ⟨v,hv⟩ := hM
      dsimp [m]
      rw [hv, Nat.mul_div_cancel_left _ hq]
    have hdecomp : ell+p*k=m := Nat.mod_add_div m p
    have hn : n=d+p*(q*k) := by
      calc
        n = b+(n-b) := by omega
        _ = b+q*m := by rw [hqm]
        _ = d+p*(q*k) := by
          rw [← hdecomp, Nat.mul_add]
          dsimp [d]
          ac_rfl
    have hqk : 0 < q*k := Nat.mul_pos hq hkpos
    have hmod : n%p=d%p := by rw [hn, Nat.add_mul_mod_self_left]
    have hdiv : n/p=d/p+q*k := by rw [hn, Nat.add_mul_div_left _ _ hp]
    have hhit : hit n p (d/p)=d := by
      unfold hit
      rw [hmod, Nat.mul_comm (d/p) p]
      exact Nat.mod_add_div d p
    have hbLt : b<d := by
      have hh : 0 < q*ell := Nat.mul_pos hq hellpos
      dsimp [d]
      omega
    refine ⟨d/p, (Nat.div_lt_iff_lt_mul hp).mpr hdJ, ?_, ?_, ?_⟩
    · omega
    · rw [hhit]
      exact hbLt
    · unfold cofactor
      rw [hdiv]
      exact ⟨k,by omega⟩

/-- Exact first-window adjacency before any target deadline T. -/
theorem first_window_row_before_iff {n b p q J T : Nat}
    (hp : 0 < p) (hq : 0 < q) (hb : b ≤ n)
    (hJq : J ≤ q) (hM : q ∣ n-b) :
    (∃ j : Nat, j < J ∧ j < n/p ∧ b < hit n p j ∧
      hit n p j < T ∧ q ∣ cofactor n p j) ↔
    (0 < ((n-b)/q)/p ∧ 0 < ((n-b)/q)%p ∧
      b+q*(((n-b)/q)%p) < J*p ∧ b+q*(((n-b)/q)%p) < T) := by
  constructor
  · rintro ⟨j,hjJ,hjn,hbd,hdT,hqc⟩
    obtain ⟨hk,hl,hd,hW⟩ := row_parameters hp hq hb hJq hM hjJ hjn hbd hqc
    exact ⟨hk,hl,hW,by omega⟩
  · rintro ⟨hk,hl,hW,hT⟩
    obtain ⟨j,hjJ,hjn,hbd,hqc⟩ :=
      (first_window_row_iff hp hq hb hJq hM).mpr ⟨hk,hl,hW⟩
    have hd := (row_parameters hp hq hb hJq hM hjJ hjn hbd hqc).2.2.1
    exact ⟨j,hjJ,hjn,hbd,by omega,hqc⟩

/-- Exact row adjacency to an actual owner before target acquisition. -/
theorem actual_owner_row_before_acquisition_iff {n b p q J : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hb : b < n) (hp : 0 < p)
    (hq : Prime q) (ho : tau q = b) (hJq : J ≤ q) :
    (∃ j : Nat, j < J ∧ j < n/p ∧ b < hit n p j ∧
      hit n p j < tau p ∧ q ∣ cofactor n p j) ↔
    (0 < ((n-b)/q)/p ∧ 0 < ((n-b)/q)%p ∧
      b+q*(((n-b)/q)%p) < J*p ∧ b+q*(((n-b)/q)%p) < tau p) := by
  have hd := h.incidence q hq (by omega : tau q < n)
  rw [ho] at hd
  exact first_window_row_before_iff hp (by have := hq.1; omega) (by omega) hJq hd

/-- Incidence of the actual acquisition ledger supplies the exact divisor.
This only identifies the row carrier; it does not estimate weighted load. -/
theorem actual_owner_first_window_row_iff {n b p q J : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hb : b < n) (hp : 0 < p)
    (hq : Prime q) (ho : tau q = b) (hJq : J ≤ q) :
    (∃ j : Nat, j < J ∧ j < n/p ∧ b < hit n p j ∧ q ∣ cofactor n p j) ↔
    (0 < ((n-b)/q)/p ∧ 0 < ((n-b)/q)%p ∧
      b+q*(((n-b)/q)%p) < J*p) := by
  have hd := h.incidence q hq (by omega : tau q < n)
  rw [ho] at hd
  exact first_window_row_iff hp (by have := hq.1; omega) (by omega) hJq hd

/-- The owner mark denominator cannot be replaced by the endpoint. -/
theorem owner_denominator_control :
    19 ∣ 465-28 ∧ hit 465 13 16=218 ∧ cofactor 465 13 16=19 ∧
    28+19*(((465-28)/19)%13)<17*13 ∧
    ¬28+19*((465/19)%13)<17*13 := by decide

/-- Removing positive remainder admits the owner itself. -/
theorem self_hit_control :
    0<((21-1)/2)/5 ∧ ((21-1)/2)%5=0 ∧
    1+2*(((21-1)/2)%5)<1*5 ∧ hit 21 5 0=1 := by decide

/-- Removing positive quotient admits the excluded endpoint and zero cofactor. -/
theorem zero_cofactor_control :
    ((7-1)/3)/5=0 ∧ 0<((7-1)/3)%5 ∧
    1+3*(((7-1)/3)%5)<2*5 ∧ hit 7 5 1=7 ∧ cofactor 7 5 1=0 := by decide

#print axioms row_parameters
#print axioms first_window_row_iff
#print axioms first_window_row_before_iff
#print axioms actual_owner_row_before_acquisition_iff
#print axioms actual_owner_first_window_row_iff
#print axioms owner_denominator_control
#print axioms self_hit_control
#print axioms zero_cofactor_control
end Erdos460.OwnerQuotientRows
