import QuarterRough

set_option warningAsError true

namespace Erdos460.HalfRough

/-- A quarter-rough offset is proper at its own scale iff some prime
divisor is at most half that offset. This is independent of greediness. -/
def HasMiddlePrime (n a : ℕ) : Prop :=
  ∃ p, p.Prime ∧ p ∣ n-a ∧ 2*p ≤ a

/-- In an even endpoint, a fixed middle-band prime p can occur in at most
one quarter-rough offset a≥8. The oddness forced by the 2-wheel excludes
the apparent second candidate at distance p. -/
theorem quarter_middle_prime_unique {n a c p : ℕ}
    (he : n % 2 = 0)
    (ha : 8 ≤ a) (hc : 8 ≤ c) (han : a < n) (hcn : c < n)
    (hqa : Quarter n a) (hqc : Quarter n c)
    (hp : p.Prime) (hpa : p ∣ n-a) (hpc : p ∣ n-c)
    (hhalfA : 2*p ≤ a) (hhalfC : 2*p ≤ c) : a = c := by
  have ha_lt := hqa p hp hpa
  have hc_lt := hqc p hp hpc
  have hnotA : ¬ 2 ∣ n-a := by
    intro hd
    have := hqa 2 Nat.prime_two hd
    omega
  have hnotC : ¬ 2 ∣ n-c := by
    intro hd
    have := hqc 2 Nat.prime_two hd
    omega
  have haodd : a % 2 = 1 := by
    have hz : (n-a) % 2 ≠ 0 := by
      intro h
      exact hnotA (Nat.dvd_iff_mod_eq_zero.mpr h)
    omega
  have hcodd : c % 2 = 1 := by
    have hz : (n-c) % 2 ≠ 0 := by
      intro h
      exact hnotC (Nat.dvd_iff_mod_eq_zero.mpr h)
    omega
  have hpnot2 : p ≠ 2 := by
    intro heq
    subst p
    have := hqa 2 Nat.prime_two hpa
    omega
  have hcop : Nat.Coprime 2 p :=
    (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hpnot2)
  rcases lt_trichotomy a c with hac | heq | hca
  · have hpd : p ∣ c-a := by
      have hs : (n-a)-(n-c) = c-a := by omega
      rw [← hs]
      exact Nat.dvd_sub hpa hpc
    have htwo : 2 ∣ c-a := by
      apply Nat.dvd_iff_mod_eq_zero.mpr
      omega
    have hboth : 2*p ∣ c-a := hcop.mul_dvd_of_dvd_of_dvd htwo hpd
    have hge : 2*p ≤ c-a := Nat.le_of_dvd (by omega) hboth
    omega
  · exact heq
  · have hpd : p ∣ a-c := by
      have hs : (n-c)-(n-a) = a-c := by omega
      rw [← hs]
      exact Nat.dvd_sub hpc hpa
    have htwo : 2 ∣ a-c := by
      apply Nat.dvd_iff_mod_eq_zero.mpr
      omega
    have hboth : 2*p ∣ a-c := hcop.mul_dvd_of_dvd_of_dvd htwo hpd
    have hge : 2*p ≤ a-c := Nat.le_of_dvd (by omega) hboth
    omega

/-- The prime-band capacity is automatic for the whole set of proper
quarter-rough candidates, before applying the greedy algorithm. -/
theorem proper_quarter_prime_band_capacity {n L U : ℕ}
    (he : n % 2 = 0) (A : Finset ℕ)
    (hA : ∀ a ∈ A, L ≤ a ∧ a ≤ U ∧ 8 ≤ a ∧ a < n ∧
      Quarter n a ∧ HasMiddlePrime n a) :
    A.card ≤ ((Finset.range (U+1)).filter
      (fun p => p.Prime ∧ L < 4*p ∧ 2*p ≤ U)).card := by
  classical
  let chosen (a : ℕ) : ℕ :=
    if ha : a ∈ A then Classical.choose (hA a ha).2.2.2.2.2 else 0
  have hw (a : ℕ) (ha : a ∈ A) :
      (chosen a).Prime ∧ chosen a ∣ n-a ∧ 2*(chosen a) ≤ a := by
    simpa [chosen, ha, HasMiddlePrime] using
      (Classical.choose_spec (hA a ha).2.2.2.2.2)
  refine Finset.card_le_card_of_injOn chosen ?_ ?_
  · intro a ha
    obtain ⟨hL,hU,h8,han,hq,_⟩ := hA a ha
    obtain ⟨hp,hpd,hhalf⟩ := hw a ha
    change chosen a ∈ (Finset.range (U+1)).filter
      (fun p => p.Prime ∧ L < 4*p ∧ 2*p ≤ U)
    simp only [Finset.mem_filter, Finset.mem_range]
    have hqbound := hq (chosen a) hp hpd
    exact ⟨by omega, hp, by omega, by omega⟩
  · intro a ha c hc heq
    obtain ⟨_,_,h8a,hna,hqa,_⟩ := hA a ha
    obtain ⟨_,_,h8c,hnc,hqc,_⟩ := hA c hc
    obtain ⟨hpa,hpda,hma⟩ := hw a ha
    obtain ⟨_,hpdc,hmc⟩ := hw c hc
    change chosen a = chosen c at heq
    exact quarter_middle_prime_unique he h8a h8c hna hnc
      hqa hqc hpa hpda (heq ▸ hpdc) hma (heq ▸ hmc)

/-- Any strict excess of quarter-rough candidates over the proposed
prime-band count already contains an offset with NO middle prime.
This is the decisive vacuity theorem for the supply-by-excess route. -/
theorem quarter_excess_forces_half_rough {n L U : ℕ}
    (he : n % 2 = 0) (A : Finset ℕ)
    (hA : ∀ a ∈ A, L ≤ a ∧ a ≤ U ∧ 8 ≤ a ∧ a < n ∧ Quarter n a)
    (hexcess : ((Finset.range (U+1)).filter
      (fun p => p.Prime ∧ L < 4*p ∧ 2*p ≤ U)).card < A.card) :
    ∃ a ∈ A, Candidate n a := by
  by_contra hno
  have hall : ∀ a ∈ A, L ≤ a ∧ a ≤ U ∧ 8 ≤ a ∧ a < n ∧
      Quarter n a ∧ HasMiddlePrime n a := by
    intro a ha
    have hnMid : ¬ Candidate n a := by
      intro hcan
      exact hno ⟨a,ha,hcan⟩
    have hmid : HasMiddlePrime n a := by
      unfold Candidate at hnMid
      unfold HasMiddlePrime
      push Not at hnMid
      exact hnMid
    exact ⟨(hA a ha).1, (hA a ha).2.1, (hA a ha).2.2.1,
      (hA a ha).2.2.2.1, (hA a ha).2.2.2.2, hmid⟩
  have hbound := proper_quarter_prime_band_capacity he A hall
  omega

/-- Under the exact anchored cap hypotheses, strict prime-band excess can
only force the already-known half-rough class. It cannot by itself certify
any newly selected *proper* quarter-rough offset. -/
theorem quarter_excess_only_via_forced_half_rough {n Y L U : ℕ}
    {B : ℕ → Prop} (hG : Greedy true n B) (he : n % 2 = 0)
    (hcap : ∀ p, p.Prime → p ∣ n → p ≤ Y)
    (A : Finset ℕ)
    (hA : ∀ a ∈ A, L ≤ a ∧ a ≤ U ∧ 8 ≤ a ∧ a < n ∧
      Quarter n a ∧ 3*Y < a)
    (hexcess : ((Finset.range (U+1)).filter
      (fun p => p.Prime ∧ L < 4*p ∧ 2*p ≤ U)).card < A.card) :
    ∃ a ∈ A, Candidate n a ∧ B a := by
  have hbase : ∀ a ∈ A, L ≤ a ∧ a ≤ U ∧ 8 ≤ a ∧ a < n ∧ Quarter n a := by
    intro a ha
    obtain ⟨hL,hU,h8,han,hq,_⟩ := hA a ha
    exact ⟨hL,hU,h8,han,hq⟩
  obtain ⟨a,ha,hcan⟩ := quarter_excess_forces_half_rough he A hbase hexcess
  obtain ⟨_,_,h8,han,_,hY⟩ := hA a ha
  refine ⟨a,ha,hcan,?_⟩
  exact primorial_half_rough_forced hG he (by omega) han hcan hcap (by omega)

/-- Small genuine boundary: n=10, a=9 has n-a=1, so it is half-rough
(and quarter-rough). But the proposed [9,9] prime band already has p=3,
so a half-rough point does not imply strict prime-band excess. -/
theorem half_rough_ten_converse_fails :
    Candidate 10 9 ∧ Quarter 10 9 ∧
      ¬ ((Finset.range (9+1)).filter
        (fun p => p.Prime ∧ 9 < 4*p ∧ 2*p ≤ 9)).card <
        ({9} : Finset ℕ).card := by
  have hnone : ∀ p, p.Prime → p ∣ 1 → False := by
    intro p hp hd
    have h1 : p = 1 := Nat.dvd_one.mp hd
    exact hp.ne_one h1
  constructor
  · intro p hp hd
    have hd' : p ∣ 1 := by simpa using hd
    exact False.elim (hnone p hp hd')
  constructor
  · intro p hp hd
    have hd' : p ∣ 1 := by simpa using hd
    exact False.elim (hnone p hp hd')
  · decide

#print axioms quarter_middle_prime_unique
#print axioms proper_quarter_prime_band_capacity
#print axioms quarter_excess_forces_half_rough
#print axioms quarter_excess_only_via_forced_half_rough
#print axioms half_rough_ten_converse_fails

end Erdos460.HalfRough
