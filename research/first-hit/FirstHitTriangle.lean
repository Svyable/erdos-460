import AcquisitionFixedPoint

set_option autoImplicit false
set_option warningAsError true

/-!
# First-hit triangularity for the actual anchored Erdős 460 greedy process

The first offset r where a prime p can divide n-r is the least nonnegative
residue n % p. If p is not acquired at this first visit, the obstruction is
a *strictly smaller* already-acquired prime q. This is unconditional, for
every endpoint n; no roughness, primorial, or statistical hypotheses occur.

The final result for large primes identifies their exact owner, not just an
upper deadline. These lemmas transport through the already-proved
Ledger ↔ Schedule ↔ Greedy equivalences.
-/

namespace Erdos460.Acquisition.FirstHit
open Erdos460.Acquisition

/-- An acquired prime cannot have an owner earlier than any incident
offset strictly below that prime. -/
theorem owner_ge_first {n p r : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hp : Prime p)
    (hrp : r < p) (hrn : r < n) (hpr : p ∣ n-r) :
    r ≤ tau p := by
  by_cases hgood : r ≤ tau p
  · exact hgood
  have ht : tau p < r := by omega
  have htn : tau p < n := by omega
  have hpt : p ∣ n-tau p := h.incidence p hp htn
  have hdiff : p ∣ r-tau p := by
    have hd : p ∣ (n-tau p) - (n-r) := Nat.dvd_sub hpt hpr
    have he : (n-tau p) - (n-r) = r-tau p := by omega
    rwa [he] at hd
  have hle : p ≤ r-tau p := Nat.le_of_dvd (by omega) hdiff
  omega

/-- Sharp first-hit dichotomy: delay of p is paid by a previously
acquired prime q < p. Its claim lies at least q earlier than r. -/
theorem first_hit_or_smaller_blocker {n p r : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hp : Prime p)
    (hrp : r < p) (hrn : r < n) (hpr : p ∣ n-r) :
    tau p = r ∨
      ∃ q, Prime q ∧ q < p ∧ q ∣ n-r ∧ tau q < r ∧ q ≤ r-tau q := by
  have hmin := owner_ge_first h hp hrp hrn hpr
  by_cases he : tau p = r
  · exact Or.inl he
  · right
    have hd : r < tau p := by omega
    obtain ⟨q,hq,_hne,hqd,hqt,hgap⟩ :=
      delayed_gap h hrn hp hpr hd
    exact ⟨q,hq,by omega,hqd,hqt,hgap⟩

/-- At a prime's first incident offset, *only earlier smaller-prime
owners matter*: larger primes cannot have claimed the offset earlier. -/
theorem first_hit_iff_no_smaller_blocker {n p r : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hp : Prime p)
    (hrp : r < p) (hrn : r < n) (hpr : p ∣ n-r) :
    tau p = r ↔
      ∀ q, Prime q → q < p → q ∣ n-r → r ≤ tau q := by
  constructor
  · intro he q hq _hqp hqd
    have hf := ((ledger_to_schedule h).owns p hp r hrn).mp he
    exact hf.1.2 q hq hqd
  · intro hsmall
    rcases first_hit_or_smaller_blocker h hp hrp hrn hpr with he | hd
    · exact he
    · obtain ⟨q,hq,hqp,hqd,hqt,_⟩ := hd
      have hbound := hsmall q hq hqp hqd
      omega

/-- Pure claim-shadow form: replace q | n-r by q | (r-owner(q)).
This is an exact finite triangular sieve for prime first visits. -/
theorem first_hit_iff_no_smaller_shadow {n p r : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hp : Prime p)
    (hrp : r < p) (hrn : r < n) (hpr : p ∣ n-r) :
    tau p = r ↔
      ∀ q, Prime q → q < p → tau q < r → ¬ q ∣ r-tau q := by
  constructor
  · intro he q hq _hqp hqt hd
    have hqtN : tau q < n := by omega
    have hqdiv : q ∣ n-tau q := h.incidence q hq hqtN
    have hqdiv2 : q ∣ n-r := by
      have hdd : q ∣ (n-tau q)-(r-tau q) := Nat.dvd_sub hqdiv hd
      have heq : (n-tau q)-(r-tau q) = n-r := by omega
      rwa [heq] at hdd
    have hf := ((ledger_to_schedule h).owns p hp r hrn).mp he
    have hnew := hf.1.2 q hq hqdiv2
    omega
  · intro hsmall
    rcases first_hit_or_smaller_blocker h hp hrp hrn hpr with he | hd
    · exact he
    · obtain ⟨q,hq,hqp,hqd,hqt,_hgap⟩ := hd
      have hdiv : q ∣ r-tau q := by
        have hqdiv : q ∣ n-tau q :=
          h.incidence q hq (by omega)
        have hqtarget : q ∣ n-r := hqd
        have hdd : q ∣ (n-tau q)-(n-r) :=
          Nat.dvd_sub hqdiv hqtarget
        rwa [show (n-tau q)-(n-r) = r-tau q by omega] at hdd
      exact False.elim (hsmall q hq hqp hqt hdiv)

private theorem mod_prime_div (n p : Nat) (_hp : 0 < p) :
    p ∣ n - n%p := by
  have he := Nat.mod_add_div n p
  have hh : n - n%p = p * (n/p) := by omega
  rw [hh]
  exact ⟨n/p, rfl⟩

/-- The canonical first occurrence is exactly n % p, for p not
dividing n. There is no choice of a different residue representative. -/
theorem first_residue_triangle {n p : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hp : Prime p)
    (hpn : p < n) (hnot : ¬ p ∣ n) :
    tau p = n%p ∨
      ∃ q, Prime q ∧ q < p ∧ q ∣ n-(n%p) ∧
        tau q < n%p ∧ q ≤ n%p-tau q := by
  have hrp : n%p < p := Nat.mod_lt _ (by have := hp.1; omega)
  have hrpos : 0 < n%p := by
    have hne : n%p ≠ 0 := by
      intro hz
      exact hnot (Nat.dvd_iff_mod_eq_zero.mpr hz)
    omega
  have hrn : n%p < n := by omega
  exact first_hit_or_smaller_blocker h hp hrp hrn (mod_prime_div n p (by omega))

/-- Every prime in (n/2,n) is acquired exactly at its sole positive
multiple below n: the prime itself, at offset n-p. -/
theorem large_prime_exact_owner {n p : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hp : Prime p)
    (hpn : p < n) (hhalf : n < 2*p) :
    tau p = n-p := by
  have hs : Schedule n tau := ledger_to_schedule h
  have hdeadline := prime_deadline hs hp (by omega : p ≤ n)
  have ht : tau p < n := by omega
  have hdiv : p ∣ n-tau p := h.incidence p hp ht
  have hnonzero : 0 < n-tau p := by omega
  have hmin : p ≤ n-tau p := Nat.le_of_dvd hnonzero hdiv
  have heq : n-tau p = p := by
    by_cases he : n-tau p = p
    · exact he
    have hgt : p < n-tau p := by omega
    have hdiv' : p ∣ (n-tau p)-p := Nat.dvd_sub hdiv (Nat.dvd_refl p)
    have hle : p ≤ (n-tau p)-p := Nat.le_of_dvd (by omega) hdiv'
    omega
  omega

/-- The large-prime mark is genuinely selected, not merely a formal
owner candidate. -/
theorem large_prime_fresh {n p : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hp : Prime p)
    (hpn : p < n) (hhalf : n < 2*p) :
    Fresh n tau (n-p) := by
  have he := large_prime_exact_owner h hp hpn hhalf
  have hd : n-p < n := by omega
  exact ((ledger_to_schedule h).owns p hp (n-p) hd).mp he |>.1

/-- Transfer from the owner ledger to the exact greedy predicate. -/
theorem large_prime_greedy {n p : Nat} {S : Nat → Prop}
    (hg : Greedy n S) (hp : Prime p)
    (hpn : p < n) (hhalf : n < 2*p) :
    S (n-p) := by
  have hl : Ledger n (owner n S) :=
    schedule_to_ledger (greedy_to_schedule hg)
  exact (greedy_iff_fresh hg (n-p)).mpr
    (large_prime_fresh hl hp hpn hhalf)

/-- Two different primes are coprime, proved directly from the
definition-zero prime predicate rather than assuming Mathlib primality. -/
theorem coprime_distinct_primes {p q : Nat}
    (hp : Prime p) (hq : Prime q) (hne : p ≠ q) :
    Nat.Coprime p q := by
  change Nat.gcd p q = 1
  rcases hp.2 (Nat.gcd p q) (Nat.gcd_dvd_left p q) with he | he
  · exact he
  · have hpq : p ∣ q := by
      rw [← he]
      exact Nat.gcd_dvd_right p q
    rcases hq.2 p hpq with h1 | h2
    · have := hp.1
      omega
    · exact False.elim (hne h2)

/-- Co-owned distinct primes must fit multiplicatively into the same
translated mark. This is the owner-capacity bridge for large primes. -/
theorem coowned_prime_product_le {n p q : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hp : Prime p) (hq : Prime q)
    (hne : p ≠ q) (ht : tau p = tau q) (htp : tau p < n) :
    p*q ≤ n-tau p := by
  have hpd : p ∣ n-tau p := h.incidence p hp htp
  have hqd : q ∣ n-tau p := by
    have hq0 : tau q < n := by omega
    have he := h.incidence q hq hq0
    rwa [← ht] at he
  have hdiv := (coprime_distinct_primes hp hq hne).mul_dvd_of_dvd_of_dvd hpd hqd
  exact Nat.le_of_dvd (by omega) hdiv

/-- Lossless ownership for primes whose product exceeds n. In particular
two distinct primes each above sqrt(n) never share any owner. -/
theorem product_large_prime_owners_injective {n p q : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hp : Prime p) (hq : Prime q)
    (hne : p ≠ q) (hpn : p < n) (_hqn : q < n)
    (hprod : n < p*q) :
    tau p ≠ tau q := by
  intro he
  have hdeadline := prime_deadline (ledger_to_schedule h) hp (by omega : p ≤ n)
  have htp : tau p < n := by
    have hp0 := hp.1
    omega
  have hbound := coowned_prime_product_le h hp hq hne he htp
  omega

#print axioms coprime_distinct_primes
#print axioms coowned_prime_product_le
#print axioms product_large_prime_owners_injective
#print axioms owner_ge_first
#print axioms first_hit_or_smaller_blocker
#print axioms first_hit_iff_no_smaller_blocker
#print axioms first_hit_iff_no_smaller_shadow
#print axioms first_residue_triangle
#print axioms large_prime_exact_owner
#print axioms large_prime_fresh
#print axioms large_prime_greedy

end Erdos460.Acquisition.FirstHit
