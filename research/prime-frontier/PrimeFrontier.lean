import Finite

/-!
# The first unclaimed prime is the second selected offset

Exact finite rigidity in the zero-anchored Erdős 460 greedy scan.
The analytic divergence problem is **not** asserted here.

If every prime below p divides n but p does not, then n-p is
p-rough and forced; no offset in [2,p) can be selected.
Conversely, a selected prefix containing only offset 1 forces
n to be divisible by every prime up to the prefix cutoff.
-/

namespace Erdos460

/-- Let `p` be prime, with all smaller primes dividing `n`, but `p ∤ n`.
Then every prime factor of `n-p` is strictly greater than `p`.
This converts the *prime coverage* hypothesis into the already certified
`Rough` predicate, rather than asserting any additional greedy rule. -/
theorem first_uncovered_prime_rough {n p : ℕ}
    (hp : p.Prime) (hpn : p < n)
    (hcover : ∀ q : ℕ, q.Prime → q < p → q ∣ n)
    (hmiss : ¬ p ∣ n) : Rough (n - p) p := by
  right
  intro q hq hqm
  by_contra hbad
  have hqle : q ≤ p := by omega
  by_cases heq : q = p
  · subst q
    have hsum : n - p + p = n := by omega
    have hpn' : p ∣ n := by
      rw [← hsum]
      exact Nat.dvd_add hqm (dvd_refl p)
    exact hmiss hpn'
  · have hqp : q < p := by omega
    have hqn : q ∣ n := hcover q hq hqp
    have hqdivp : q ∣ p := by
      have hdiff : n - (n-p) = p := by omega
      rw [← hdiff]
      exact Nat.dvd_sub hqn hqm
    have hqp' : q = p := (hp.dvd_iff_eq hq.ne_one).mp hqdivp
    exact heq hqp'

/-- The first prime not dividing the anchor gives a forced positive
selected offset, provided that offset is below n. -/
theorem first_uncovered_prime_selected {n p : ℕ} {A : Finset ℕ}
    (hG : Greedy true n A) (hp : p.Prime) (hpn : p < n)
    (hcover : ∀ q : ℕ, q.Prime → q < p → q ∣ n)
    (hmiss : ¬ p ∣ n) : n - p ∈ A := by
  classical
  have hrough : n - p ∈ roughSet n := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Ico.mpr (by omega), ?_⟩
    have hcut : n - (n - p) = p := by omega
    rw [hcut]
    exact first_uncovered_prime_rough hp hpn hcover hmiss
  exact rough_forced hG hrough

/-- Together, the anchor blocks *all* offsets 2,...,p-1,
while offset p is selected. The positive offset 1 is already forced by
`rough_forced`. -/
theorem first_uncovered_prime_frontier {n p : ℕ} {A : Finset ℕ}
    (hG : Greedy true n A) (hp : p.Prime) (hpn : p < n)
    (hcover : ∀ q : ℕ, q.Prime → q < p → q ∣ n)
    (hmiss : ¬ p ∣ n) :
    (∀ d : ℕ, 2 ≤ d → d < p → n - d ∉ A) ∧ n - p ∈ A := by
  constructor
  · intro d hd hdp
    exact initial_zero_prefix_blocked hG (show p-1 < n by omega)
      (fun q hq hqp => hcover q hq (by omega)) d hd (by omega)
  · exact first_uncovered_prime_selected hG hp hpn hcover hmiss

/-- Exact reverse rigidity: a singleton positive prefix up to D occurs
if and only if the anchor is divisible by every prime at most D.

Unlike a certificate using arbitrary prime blockers, this recovers
an arithmetic constraint on the *actual endpoint n* from its true
greedy history. The strict assumption D<n is essential because the
scan stops before offset n. -/
theorem initial_zero_prefix_iff_prime_cover {n D : ℕ} {A : Finset ℕ}
    (hG : Greedy true n A) (hn : D < n) :
    (∀ d : ℕ, 2 ≤ d → d ≤ D → n - d ∉ A) ↔
      (∀ p : ℕ, p.Prime → p ≤ D → p ∣ n) := by
  constructor
  · intro hno
    have hprime : ∀ p : ℕ, p.Prime → p ≤ D → p ∣ n := by
      intro p
      induction p using Nat.strong_induction_on with
      | h p ih =>
        intro hp hpD
        by_contra hmiss
        have hcover : ∀ q : ℕ, q.Prime → q < p → q ∣ n := by
          intro q hq hqp
          exact ih q hqp hq (by omega)
        exact hno p hp.two_le hpD
          (first_uncovered_prime_selected hG hp (by omega) hcover hmiss)
    exact hprime
  · intro hcover
    exact initial_zero_prefix_blocked hG hn hcover

/-- Concrete boundary control: for n=30, the first prime not dividing
the anchor is 7; offset 7 is selected and offsets 2 through 6 are absent. -/
theorem thirty_first_uncovered_prime {A : Finset ℕ}
    (hG : Greedy true 30 A) :
    23 ∈ A ∧ ∀ d : ℕ, 2 ≤ d → d < 7 → 30 - d ∉ A := by
  have h := first_uncovered_prime_frontier hG (show Nat.Prime 7 by norm_num)
    (by omega : 7 < 30) (by
      intro q hq hq7
      interval_cases q <;> norm_num at hq ⊢)
    (by norm_num : ¬ 7 ∣ 30)
  exact ⟨h.2, h.1⟩

#print axioms Erdos460.first_uncovered_prime_rough
#print axioms Erdos460.first_uncovered_prime_selected
#print axioms Erdos460.first_uncovered_prime_frontier
#print axioms Erdos460.initial_zero_prefix_iff_prime_cover
#print axioms Erdos460.thirty_first_uncovered_prime

end Erdos460
