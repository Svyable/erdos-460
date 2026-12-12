import Finite

/-!
# Prime-hole shell construction for Erdős #460

If every prime at most T except q divides n, but q does not divide n, then
every positive q-power below T is a forced selected offset. Conversely,
any selected offset within the T-prefix must be a q-power.

This is an exact statement about the anchored, strict finite greedy rule,
not an asymptotic solution of Erdős #460.
-/

set_option warningAsError true

namespace Erdos460.PrimeHole

/-- A positive number whose every prime divisor is q is a power of q. -/
theorem power_of_unique_prime (q : ℕ) (hq : q.Prime) :
    ∀ a : ℕ, 0 < a →
      (∀ p : ℕ, p.Prime → p ∣ a → p = q) →
      ∃ k : ℕ, a = q ^ k := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro ha hall
    by_cases h1 : a = 1
    · exact ⟨0, by simp [h1]⟩
    have hmf : a.minFac.Prime := Nat.minFac_prime (by omega)
    have hmd : a.minFac ∣ a := Nat.minFac_dvd a
    have hmq : a.minFac = q := hall a.minFac hmf hmd
    have hqa : q ∣ a := by rwa [hmq] at hmd
    obtain ⟨t, ht⟩ := hqa
    have htpos : 0 < t := by
      by_contra hh
      have ht0 : t = 0 := by omega
      subst t
      simp at ht
      omega
    have hlt : t < a := by
      have htw : t < q*t := by
        calc
          t < 2*t := by omega
          _ ≤ q*t := Nat.mul_le_mul_right t hq.two_le
      omega
    have htall : ∀ p : ℕ, p.Prime → p ∣ t → p = q := by
      intro p hp hpt
      apply hall p hp
      rw [ht]
      exact dvd_mul_of_dvd_right hpt q
    obtain ⟨k, hk⟩ := ih t hlt htpos htall
    refine ⟨k+1, ?_⟩
    rw [ht, hk, pow_succ]
    ac_rfl

/-- Every prime at most T, other than q, is already anchored. -/
def CoveredExcept (n T q : ℕ) : Prop :=
  ¬ q ∣ n ∧ ∀ p : ℕ, p.Prime → p ≤ T → p ≠ q → p ∣ n

/-- The translate of a positive q-power below T has no prime divisor at
most T. This is stronger than merely being admissible for its own offset. -/
theorem power_translate_rough {n T q k : ℕ}
    (hq : q.Prime) (hcover : CoveredExcept n T q)
    (hk : 0 < k) (hpow : q ^ k ≤ T) (hTn : T < n) :
    Rough (n-q^k) (q^k) := by
  right
  intro p hp hpd
  by_contra h
  have hple : p ≤ q^k := Nat.le_of_not_gt h
  have hpT : p ≤ T := hple.trans hpow
  by_cases hpeq : p = q
  · subst p
    have hqpow : q ∣ q^k := dvd_pow_self q (by omega)
    have hsum : n - q^k + q^k = n := by omega
    have hqn : q ∣ n := by
      rw [← hsum]
      exact dvd_add hpd hqpow
    exact hcover.1 hqn
  · have hpn : p ∣ n := hcover.2 p hp hpT hpeq
    have hpdq : p ∣ q^k := by
      have hs : p ∣ n - (n - q^k) := Nat.dvd_sub hpn hpd
      have heq : n - (n - q^k) = q^k := by omega
      rwa [heq] at hs
    have hpq : p = q :=
      (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hpdq)
    exact hpeq hpq

/-- Arbitrarily deep prime-hole powers are *actually* selected by the
anchored greedy rule, provided their offsets remain within T. -/
theorem power_forced {n T q k : ℕ} {A : Finset ℕ}
    (hG : Greedy true n A)
    (hq : q.Prime) (hcover : CoveredExcept n T q)
    (hk : 0 < k) (hpow : q ^ k ≤ T) (hTn : T < n) :
    n - q^k ∈ A := by
  classical
  have hpos : 0 < q ^ k := pow_pos hq.pos _
  have hm : n-q^k ∈ roughSet n := by
    change n-q^k ∈ (Finset.Ico 1 n).filter
      (fun m => Rough m (n-m))
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_Ico.mpr
      omega
    · have hsub : n - (n - q^k) = q^k := by omega
      simpa only [hsub] using power_translate_rough hq hcover hk hpow hTn
  exact rough_forced hG hm



/-- An actual anchored-greedy selected offset at most T must be a power of q:
every other prime factor divides the anchor. -/
theorem selected_only_power {n T q a : ℕ} {A : Finset ℕ}
    (hG : Greedy true n A)
    (hq : q.Prime) (hcover : CoveredExcept n T q)
    (ha : 0 < a) (haT : a ≤ T) (hTn : T < n)
    (hsel : n - a ∈ A) : ∃ k : ℕ, a = q ^ k := by
  apply power_of_unique_prime q hq a ha
  intro p hp hpa
  by_contra hpq
  have hpaT : p ≤ T := (Nat.le_of_dvd ha hpa).trans haT
  have hpn : p ∣ n := hcover.2 p hp hpaT hpq
  have hpna : p ∣ n-a := Nat.dvd_sub hpn hpa
  exact (selected_avoids_prime_of_dvd_n hG hsel hp hpn) hpna

/-- The offset 1 is always selected in the strict anchored scan. -/
theorem one_offset_forced {n : ℕ} {A : Finset ℕ}
    (hG : Greedy true n A) (hn : 1 < n) : n - 1 ∈ A := by
  classical
  have hm : n - 1 ∈ roughSet n := by
    change n - 1 ∈ (Finset.Ico 1 n).filter
      (fun m => Rough m (n-m))
    apply Finset.mem_filter.mpr
    constructor
    · exact Finset.mem_Ico.mpr (by omega)
    · right
      intro p hp _
      have hsub : n-(n-1)=1 := by omega
      have hp2 : 1 < p := hp.one_lt
      omega
  exact rough_forced hG hm

/-- Exact original-history prime-hole classification for 1≤a≤T.
Not a surrogate residue model: the conclusion is membership in Finite.Greedy. -/
theorem selected_iff_power {n T q a : ℕ} {A : Finset ℕ}
    (hG : Greedy true n A)
    (hq : q.Prime) (hcover : CoveredExcept n T q)
    (ha : 0 < a) (haT : a ≤ T) (hTn : T < n) :
    n-a ∈ A ↔ ∃ k : ℕ, a=q^k := by
  constructor
  · exact selected_only_power hG hq hcover ha haT hTn
  · rintro ⟨k, rfl⟩
    by_cases hk : k = 0
    · subst k
      simpa using one_offset_forced hG (by omega)
    · exact power_forced hG hq hcover (Nat.pos_of_ne_zero hk) haT hTn

#print axioms power_of_unique_prime
#print axioms power_translate_rough
#print axioms power_forced
#print axioms selected_only_power
#print axioms one_offset_forced
#print axioms selected_iff_power

end Erdos460.PrimeHole
