import OwnerCuts

namespace Erdos460.PrimeTicket
open Erdos460.Acquisition Erdos460.OwnerCuts Erdos460.SeedRetirement

/-- Binary length controls all distinct prime divisors of a single integer. -/
private theorem prime_product (qs : List Nat) (k : Nat)
    (hp : ∀ q ∈ qs, Prime q) (hn : qs.Nodup) (hd : ∀ q ∈ qs, q ∣ k) :
    qs.prod ∣ k := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    obtain ⟨hnot,hnd⟩ := List.nodup_cons.mp hn
    have hq := hp q (by simp)
    have hr : ∀ r ∈ qs, q.Coprime r := by
      intro r h
      exact prime_coprime_distinct hq (hp r (by simp [h])) (by
        intro e
        exact hnot (e.symm ▸ h))
    have hc : q.Coprime qs.prod := by
      clear ih hnot hp hd hnd hn
      induction qs with
      | nil => simp
      | cons r rs ih =>
        rw [List.prod_cons]
        exact (hr r (by simp)).mul_right (ih (fun s hs => hr s (by simp [hs])))
    rw [List.prod_cons]
    exact hc.mul_dvd_of_dvd_of_dvd (hd q (by simp))
      (ih (fun r h => hp r (by simp [h])) hnd (fun r h => hd r (by simp [h])))

theorem divisor_bits (qs : List Nat) {k : Nat} (hk : 0 < k)
    (hp : ∀ q ∈ qs, Prime q) (hn : qs.Nodup) :
    sumBy Nat.log2 (qs.filter (fun q => decide (q ∣ k))) ≤ Nat.log2 k := by
  let ds := qs.filter (fun q => decide (q ∣ k))
  have hd : ∀ q ∈ ds, q ∣ k := fun q h => of_decide_eq_true (List.mem_filter.mp h).2
  have hp' : ∀ q ∈ ds, Prime q := fun q h => hp q (List.mem_filter.mp h).1
  have hnd : ds.Nodup := List.Pairwise.filter _ hn
  have hdiv := prime_product ds k hp' hnd hd
  have low (ps : List Nat) (hs : ∀ q ∈ ps, Prime q) :
      2 ^ sumBy Nat.log2 ps ≤ ps.prod := by
    induction ps with
    | nil => simp [sumBy]
    | cons q ps ih =>
      have hq := (hs q (by simp)).1
      rw [sumBy, Nat.pow_add, List.prod_cons]
      exact Nat.mul_le_mul (Nat.log2_self_le (by omega)) (ih (fun r h => hs r (by simp [h])))
  exact (Nat.le_log2 (by omega : k ≠ 0)).mpr
    (Nat.le_trans (low ds hp') (Nat.le_of_dvd hk hdiv))

private theorem pieces (n : Nat) (qs : List Nat) :
    sumBy (fun q => ((n+1)/q)*q.log2) qs =
      sumBy (fun q => (n/q)*q.log2) qs +
        sumBy Nat.log2 (qs.filter (fun q => decide (q ∣ n+1))) := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    rw [sumBy, sumBy, ih, Nat.succ_div]
    by_cases h : q ∣ n+1
    · simp [h, sumBy, Nat.add_mul]; omega
    · simp [h] <;> omega

/-- Exact elementary replacement for the prime harmonic estimate. -/
theorem all_multiples (qs : List Nat) (hp : ∀ q ∈ qs, Prime q) (hn : qs.Nodup)
    (n : Nat) : sumBy (fun q => (n/q)*q.log2) qs ≤ n*n.log2 := by
  induction n with
  | zero =>
    clear hp hn
    induction qs with
    | nil => simp [sumBy]
    | cons q qs ih => simpa [sumBy] using ih
  | succ n ih =>
    rw [pieces]
    have hd := divisor_bits qs (show 0 < n+1 by omega) hp hn
    have hlog : n.log2 ≤ (n+1).log2 := by
      by_cases h : n = 0
      · subst n; decide
      exact (Nat.le_log2 (by omega : n+1 ≠ 0)).mpr
        (Nat.le_trans (Nat.log2_self_le h) (by omega))
    have hh := Nat.mul_le_mul_left n hlog
    rw [Nat.succ_mul]
    omega

/-- Compare the bit lengths at the actual separated scales R*q < p.
The integer quotient p/(R*q) absorbs the loss in the logarithm. -/
theorem transfer_bits {p q R : Nat} (hq : 1 < q) (hR : 0 < R)
    (hRq : R ≤ q) (hsep : R*q < p) :
    (R*q)*p.log2 ≤ 4*q.log2*p := by
  let d := p/(R*q)
  have hpos := Nat.mul_pos hR (show 0 < q by omega)
  have hd : 1 ≤ d := (Nat.le_div_iff_mul_le hpos).mpr (by simpa using Nat.le_of_lt hsep)
  have hq1 : 1 ≤ q.log2 := (Nat.le_log2 (by omega : q ≠ 0)).mpr (by simp; omega)
  have hdp : d*(R*q) ≤ p := Nat.div_mul_le_self _ _
  have hlow : p < (d+1)*(R*q) := by
    rw [Nat.succ_mul]
    exact Nat.lt_div_mul_add hpos
  have hpow : d+1 ≤ 2^d := Nat.lt_two_pow_self
  have hqpow : q ≤ 2^(q.log2+1) := Nat.le_of_lt Nat.lt_log2_self
  have hbit : p.log2 < d + (q.log2+1 + (q.log2+1)) := by
    apply (Nat.log2_lt (by omega : p ≠ 0)).mpr
    rw [Nat.pow_add, Nat.pow_add]
    exact Nat.lt_of_lt_of_le hlow
      (Nat.mul_le_mul hpow (Nat.mul_le_mul (Nat.le_trans hRq hqpow) hqpow))
  have h1 := Nat.mul_le_mul_left d hq1
  have h2 := Nat.mul_le_mul_right q.log2 hd
  rw [Nat.mul_one] at h1
  rw [Nat.one_mul] at h2
  have hcost : p.log2 ≤ 4*(d*q.log2) := by omega
  calc
    (R*q)*p.log2 ≤ (R*q)*(4*(d*q.log2)) := Nat.mul_le_mul_left _ hcost
    _ = 4*q.log2*(d*(R*q)) := by ac_rfl
    _ ≤ 4*q.log2*p := Nat.mul_le_mul_left _ hdp

/-- The weight is measured in common integer units D, so p*w ≤ D*log2 p.
No assumption of bounded total selected weight is used. -/
theorem ticket_floor {p q R D w n : Nat} (hq : 1 < q) (hR : 0 < R)
    (hRq : R ≤ q) (hsep : R*q < p) (hqn : q ≤ n)
    (hw : p*w ≤ D*p.log2) :
    n*R*w ≤ 8*D*((n/q)*q.log2) := by
  have h0 : 0 < q := by omega
  have hp0 : 0 < p := by omega
  have hl : (R*q)*w ≤ 4*D*q.log2 := by
    apply Nat.le_of_mul_le_mul_left _ hp0
    calc
      p*((R*q)*w) = (R*q)*(p*w) := by ac_rfl
      _ ≤ (R*q)*(D*p.log2) := Nat.mul_le_mul_left _ hw
      _ = D*((R*q)*p.log2) := by ac_rfl
      _ ≤ D*(4*q.log2*p) := Nat.mul_le_mul_left _ (transfer_bits hq hR hRq hsep)
      _ = p*(4*D*q.log2) := by ac_rfl
  have hdiv : 1 ≤ n/q := (Nat.le_div_iff_mul_le h0).mpr (by simpa)
  have h1 := Nat.mul_le_mul_right q hdiv
  rw [Nat.one_mul] at h1
  have h2 := Nat.lt_div_mul_add (a := n) h0
  have h3 : n ≤ 2*(n/q*q) := by omega
  calc
    n*R*w ≤ 2*(n/q*q)*R*w := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h3)
    _ = 2*(n/q)*((R*q)*w) := by ac_rfl
    _ ≤ 2*(n/q)*(4*D*q.log2) := Nat.mul_le_mul_left _ hl
    _ = 8*D*((n/q)*q.log2) := by rw [show 8 = 2*4 by decide]; ac_rfl

/-- Select one legal incident row per positive owner across ALL blocks.
The selected rows may coincide. Labels do not, since their owner is a function.
Use the maximum incident weight for the additive rounding allowance, or any
smaller ticket. The estimate only needs legal label separation and primality. -/
theorem distinct_owner_tickets {n Z R D : Nat} {tau : Nat → Nat}
    (hn : 0 < n) (hR : 0 < R) (hz : R ≤ Z)
    (bs : List Nat) (hb : bs.Nodup) (q : Nat → Nat) (r : Nat → Row)
    (w : Nat → Nat)
    (ht : ∀ b ∈ bs, Legal n Z R tau (r b) (q b) ∧ tau (q b) = b ∧
      (r b).1 ≤ n ∧ (r b).1*w b ≤ D*(r b).1.log2) :
    R*sumBy w bs ≤ 8*D*n.log2 := by
  have hlabels (us : List Nat) (hsub : ∀ b ∈ us, b ∈ bs) (hu : us.Nodup) :
      (us.map q).Nodup := by
    induction us with
    | nil => simp
    | cons b us ih =>
      obtain ⟨hno,hnd⟩ := List.nodup_cons.mp hu
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_,ih (fun x hx => hsub x (by simp [hx])) hnd⟩
      intro hh
      obtain ⟨x,hx,he⟩ := List.mem_map.mp hh
      have h1 := (ht b (hsub b (by simp))).2.1
      have h2 := (ht x (hsub x (by simp [hx]))).2.1
      rw [he,h1] at h2
      exact hno (h2.symm ▸ hx)
  have primes : ∀ p ∈ bs.map q, Prime p := by
    intro p hp
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hp
    exact (ht b hb).1.1
  have hsum (us : List Nat) (hsub : ∀ b ∈ us, b ∈ bs) :
      n*R*sumBy w us ≤ 8*D*sumBy (fun p => n/p*p.log2) (us.map q) := by
    induction us with
    | nil => simp [sumBy]
    | cons b us ih =>
      obtain ⟨⟨hq,_,_,hbig,_,_,hsep⟩,_,hp,hw⟩ := ht b (hsub b (by simp))
      have hqn : q b ≤ n := by
        have hh := Nat.mul_le_mul_right (q b) hR
        rw [Nat.one_mul] at hh
        omega
      rw [sumBy, List.map_cons, sumBy, Nat.mul_add, Nat.mul_add]
      exact Nat.add_le_add (ticket_floor hq.1 hR (by omega) hsep hqn hw)
        (ih (fun x hx => hsub x (by simp [hx])))
  have hmul := all_multiples (bs.map q) primes (hlabels bs (fun _ h => h) hb) n
  apply Nat.le_of_mul_le_mul_left _ hn
  calc
    n*(R*sumBy w bs) = n*R*sumBy w bs := by rw [Nat.mul_assoc]
    _ ≤ 8*D*sumBy (fun p => n/p*p.log2) (bs.map q) := hsum bs (fun _ h => h)
    _ ≤ 8*D*(n*n.log2) := Nat.mul_le_mul_left _ hmul
    _ = n*(8*D*n.log2) := by ac_rfl

theorem tight_divisor : sumBy Nat.log2 [2,3] = Nat.log2 6 := by decide


/-- At n=13 the owner of 2 is 1. The row (5,0) hits offset 3.
Repeating its ticket 61 times defeats the estimate if distinctness is deleted.
Only the value of the owner map at 2 is read in this test. -/
theorem repeated_ticket :
    Legal 13 1 1 (fun _ => 1) (5,0) 2 ∧
    5*2 ≤ 5*Nat.log2 5 ∧
    8*5*Nat.log2 13 < sumBy (fun _ => 2) (List.replicate 61 1) := by
  have prime2 : Prime 2 := by
    refine ⟨by decide, ?_⟩
    intro d hd
    have hle := Nat.le_of_dvd (by decide : 0 < 2) hd
    have hn : d ≠ 0 := by
      intro he
      subst d
      simp at hd
    omega
  exact ⟨⟨prime2,by decide⟩,by decide⟩

#print axioms repeated_ticket
#print axioms divisor_bits
#print axioms all_multiples
#print axioms transfer_bits
#print axioms ticket_floor
#print axioms distinct_owner_tickets
#print axioms tight_divisor
end Erdos460.PrimeTicket
