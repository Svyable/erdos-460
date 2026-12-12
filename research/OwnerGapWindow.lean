import OwnerWindow

/-! Stronger one-target budget on the actual acquisition ledger.
Each distinct owner label divides one nonzero offset gap. Products of
these gaps dominate the coarse two-target window envelope. -/
namespace Erdos460.OwnerGapWindow
open Erdos460.Acquisition Erdos460.SeedRetirement Erdos460.OwnerProfile
open Erdos460.OwnerWindow

/-- An unacquired target is not an anchor divisor, so its first hit is positive. -/
theorem late_remainder_positive {n b p : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hb : Fresh n tau b) (hp : Prime p)
    (hlate : b < tau p) : 0 < n%p := by
  have hn : 0 < n := by have := hb.1; omega
  have hanchor := anchor_owner (ledger_to_schedule h) hn hp
  by_cases he : n%p = 0
  · have ht := hanchor.mpr (Nat.dvd_of_mod_eq_zero he)
    omega
  · omega

private theorem hit_factor_le {n p j : Nat} (hj : j ≤ n/p) :
    n-hit n p j = p*cofactor n p j := by
  unfold hit cofactor
  rw [Nat.mul_sub, Nat.mul_comm p j]
  have h := Nat.mod_add_div n p
  have hh := Nat.mul_le_mul_left p hj
  rw [Nat.mul_comm p j] at hh
  omega

/-- No slot can equal an owner at which its target is still unacquired. -/
theorem hit_ne_owner {n b p j : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hb : Fresh n tau b) (hp : Prime p)
    (hlate : b < tau p) : hit n p j ≠ b := by
  intro he
  have hfree := late_not_owner_dvd h hb hp hlate
  have hnd : p ∣ n-n%p := by
    have hi := Nat.mod_add_div n p
    have hid : n-n%p = p*(n/p) := by omega
    rw [hid]
    exact Nat.dvd_mul_right _ _
  have hjp : p ∣ j*p := Nat.dvd_mul_left _ _
  have hd := Nat.dvd_sub hnd hjp
  have hid : (n-n%p)-j*p = n-hit n p j := by unfold hit; omega
  rw [hid,he] at hd
  exact hfree hd

def gapFactors (n b p J : Nat) : List Nat :=
  (List.range J).map (fun j => distance (hit n p j) b)

/-- All J gap factors are positive and below max(b,Jp), including slots
before the owner and slots beyond the selected witness subfamily. -/
theorem gap_factor_bounds {n b p J : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hb : Fresh n tau b) (hp : Prime p)
    (hlate : b < tau p) :
    ∀ d ∈ gapFactors n b p J, 0 < d ∧ d < max b (J*p) := by
  intro d hd
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hd
  have hjJ := List.mem_range.mp hj
  have hp0 : 0 < p := by have := hp.1; omega
  have hrem := late_remainder_positive h hb hp hlate
  have hrp := Nat.mod_lt n hp0
  have hm := Nat.mul_le_mul_right p (show j+1 ≤ J by omega)
  rw [Nat.add_mul,Nat.one_mul] at hm
  have hne := hit_ne_owner (j:=j) h hb hp hlate
  have hbmax := Nat.le_max_left b (J*p)
  have hpmax := Nat.le_max_right b (J*p)
  unfold hit at hne
  unfold hit distance
  omega

/-- Actual ownership and cofactor divisibility force gap divisibility. -/
theorem actual_label_dvd_gap {n b p q j : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hb : Fresh n tau b) (hq : Prime q)
    (ho : tau q = b) (hj : j ≤ n/p)
    (hc : q ∣ cofactor n p j) :
    q ∣ distance (hit n p j) b := by
  have hbn : b ≤ n := by have := hb.1; omega
  have hM := h.incidence q hq (by have := hb.1; omega : tau q < n)
  rw [ho] at hM
  have hd : q ∣ n-hit n p j := by
    rw [hit_factor_le hj]
    exact Nat.dvd_mul_left_of_dvd hc p
  have hhit : hit n p j ≤ n := by
    have hdiv := Nat.mod_add_div n p
    have hm := Nat.mul_le_mul_right p hj
    rw [Nat.mul_comm (n/p) p] at hm
    unfold hit
    omega
  apply balance_dvd_distance hM hd
  omega

private theorem member_dvd_product {d : Nat} :
    ∀ xs : List Nat, d ∈ xs → d ∣ xs.prod
  | [], h => by simp at h
  | x::xs, h => by
    simp only [List.prod_cons]
    rcases List.mem_cons.mp h with he | ht
    · subst x; exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_mul_left_of_dvd (member_dvd_product xs ht) x

/-- Exact product divisibility needs one target, with arbitrary slot choice
for each distinct label; label-to-slot injectivity is not assumed. -/
theorem actual_gap_window_product_dvd {n b p J : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hb : Fresh n tau b)
    (qs : List Nat) (hn : qs.Nodup)
    (hprime : ∀ q ∈ qs, Prime q) (howner : ∀ q ∈ qs, tau q = b)
    (slot : Nat → Nat)
    (hslot : ∀ q ∈ qs, slot q < J ∧ slot q ≤ n/p ∧
      q ∣ cofactor n p (slot q)) :
    qs.prod ∣ (gapFactors n b p J).prod := by
  apply prime_product_dvd qs hn hprime
  intro q hq
  obtain ⟨hj,hjmax,hc⟩ := hslot q hq
  have hd := actual_label_dvd_gap h hb (hprime q hq) (howner q hq) hjmax hc
  apply Nat.dvd_trans hd
  apply member_dvd_product
  exact List.mem_map.mpr ⟨slot q,List.mem_range.mpr hj,rfl⟩

private theorem positive_product : ∀ xs : List Nat,
    (∀ d ∈ xs, 0 < d) → 0 < xs.prod
  | [], _ => by simp
  | x::xs, h => by
    simp only [List.prod_cons]
    exact Nat.mul_pos (h x (by simp))
      (positive_product xs (fun d hd => h d (by simp [hd])))

private theorem product_le_power (E : Nat) : ∀ xs : List Nat,
    (∀ d ∈ xs, d ≤ E) → xs.prod ≤ E^xs.length
  | [], _ => by simp
  | x::xs, h => by
    have ht := product_le_power E xs (fun d hd => h d (by simp [hd]))
    simpa only [List.prod_cons,List.length_cons,Nat.pow_succ,Nat.mul_comm] using
      Nat.mul_le_mul (h x (by simp)) ht

private theorem product_lt_power {E : Nat} : ∀ xs : List Nat,
    xs ≠ [] → (∀ d ∈ xs, 0 < d ∧ d < E) → xs.prod < E^xs.length
  | [], he, _ => (he rfl).elim
  | x::xs, _, h => by
    have htpos := positive_product xs (fun d hd => (h d (by simp [hd])).1)
    have htle := product_le_power E xs (fun d hd => Nat.le_of_lt (h d (by simp [hd])).2)
    have h1 := Nat.mul_lt_mul_of_pos_right (h x (by simp)).2 htpos
    have h2 := Nat.mul_le_mul_left E htle
    simpa only [List.prod_cons,List.length_cons,Nat.pow_succ,Nat.mul_comm] using
      Nat.lt_of_lt_of_le h1 h2

/-- Strong one-target window budget on the same actual owner and endpoint. -/
theorem actual_gap_window_product_lt {n b p J : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hb : Fresh n tau b) (hp : Prime p)
    (hlate : b < tau p) (hJ : 0 < J)
    (qs : List Nat) (hn : qs.Nodup)
    (hprime : ∀ q ∈ qs, Prime q) (howner : ∀ q ∈ qs, tau q = b)
    (slot : Nat → Nat)
    (hslot : ∀ q ∈ qs, slot q < J ∧ slot q ≤ n/p ∧
      q ∣ cofactor n p (slot q)) :
    qs.prod < (max b (J*p))^J := by
  have hf := gap_factor_bounds (J:=J) h hb hp hlate
  have hpfs := positive_product (gapFactors n b p J) (fun d hd => (hf d hd).1)
  have hdiv := actual_gap_window_product_dvd h hb qs hn hprime howner slot hslot
  have hlen : (gapFactors n b p J).length = J := by simp [gapFactors]
  have hne : gapFactors n b p J ≠ [] := by
    intro he
    rw [he] at hlen
    simp only [List.length_nil] at hlen
    omega
  have hpow := product_lt_power (gapFactors n b p J) hne hf
  rw [hlen] at hpow
  exact Nat.lt_of_le_of_lt (Nat.le_of_dvd hpfs hdiv) hpow

/-- The new one-target power budget is always at least as strong as the
coarse 2J-1 two-target determinant envelope, when its inputs are actual. -/
theorem gap_power_le_determinant_power {b p r J : Nat}
    (hp : 0 < p) (hpr : p < r) (hJ : 0 < J) :
    (max b (J*p))^J ≤ (J*(p*r)+b*(r-p))^(2*J-1) := by
  have hr : 0 < r := by omega
  have hgap : 0 < r-p := by omega
  have h1 := Nat.mul_le_mul_left J (Nat.le_mul_of_pos_right p hr)
  have h2 := Nat.le_mul_of_pos_right b hgap
  have hmax : max b (J*p) ≤ J*(p*r)+b*(r-p) := by omega
  have hpos : 0 < J*(p*r)+b*(r-p) := by
    have hh := Nat.mul_pos hJ (Nat.mul_pos hp hr)
    omega
  exact Nat.le_trans (Nat.pow_le_pow_left hmax J)
    (Nat.pow_le_pow_right hpos (show J ≤ 2*J-1 by omega))

#print axioms late_remainder_positive
#print axioms hit_ne_owner
#print axioms gap_factor_bounds
#print axioms actual_label_dvd_gap
#print axioms actual_gap_window_product_dvd
#print axioms actual_gap_window_product_lt
#print axioms gap_power_le_determinant_power
end Erdos460.OwnerGapWindow
