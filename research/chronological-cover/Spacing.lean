import Prefix

namespace ChronologicalCover

/-- A blocking resource p shared by an owner b and a later candidate d
must divide their offset gap: the CRT congruence is forced by
actual translates n-b, n-d. -/
theorem blocking_prime_divides_gap (n b d p : Nat)
    (hbd : b < d) (hdn : d < n)
    (hp : p ∣ n-b) (hd : p ∣ n-d) : p ∣ d-b := by
  have hdiv := Nat.dvd_sub hp hd
  have hgap : (n-b)-(n-d) = d-b := by omega
  simpa only [hgap] using hdiv

/-- One fixed owner-prime column is an arithmetic progression:
any two blocked candidates are at least p apart, even when
one owner blocks arbitrarily many offsets. -/
theorem repeated_blocker_spacing (n b d₁ d₂ p : Nat)
    (hb₁ : b < d₁) (hdiff : d₁ < d₂) (hdn : d₂ < n)
    (howner : p ∣ n-b)
    (hfirst : p ∣ n-d₁) (hsecond : p ∣ n-d₂) :
    p ∣ d₂-d₁ := by
  have hbdn : d₁ < n := by omega
  have hg₁ := blocking_prime_divides_gap n b d₁ p hb₁ hbdn howner hfirst
  have hg₂ := blocking_prime_divides_gap n b d₂ p (by omega) hdn howner hsecond
  have hdiv := Nat.dvd_sub hg₂ hg₁
  have hgap : (d₂-b)-(d₁-b) = d₂-d₁ := by omega
  simpa only [hgap] using hdiv

/-- Quantitative gap, with no primality assumption. -/
theorem repeated_blocker_minimum_gap (n b d₁ d₂ p : Nat)
    (_hp : 0 < p)
    (hb₁ : b < d₁) (hdiff : d₁ < d₂) (hdn : d₂ < n)
    (howner : p ∣ n-b)
    (hfirst : p ∣ n-d₁) (hsecond : p ∣ n-d₂) :
    p ≤ d₂-d₁ :=
  Nat.le_of_dvd (by omega) (repeated_blocker_spacing
    n b d₁ d₂ p hb₁ hdiff hdn howner hfirst hsecond)

/-- When the two blocked candidates are ODD and p is coprime to 2,
the wheel doubles the minimum spacing from p to 2p. -/
theorem odd_blocker_twice_spacing (n b d₁ d₂ p : Nat)
    (hcop : Nat.Coprime 2 p)
    (hb₁ : b < d₁) (hdiff : d₁ < d₂) (hdn : d₂ < n)
    (hodd₁ : d₁ % 2 = 1) (hodd₂ : d₂ % 2 = 1)
    (howner : p ∣ n-b)
    (hfirst : p ∣ n-d₁) (hsecond : p ∣ n-d₂) :
    2*p ≤ d₂-d₁ := by
  have hpdiv : p ∣ d₂-d₁ := repeated_blocker_spacing
    n b d₁ d₂ p hb₁ hdiff hdn howner hfirst hsecond
  have heven : 2 ∣ d₂-d₁ := Nat.dvd_of_mod_eq_zero (by omega)
  have h2p : 2*p ∣ d₂-d₁ := hcop.mul_dvd_of_dvd_of_dvd heven hpdiv
  exact Nat.le_of_dvd (by omega) h2p

/-- A future rejected candidate sharing a nontrivial factor p
with an actually selected owner cannot itself be selected.
This is the GREEDY compatibility rule; the owner may still
block arbitrarily many later candidates with the same p. -/
theorem owner_blocks_later_candidate (n b d p : Nat)
    (hb : b ∈ CausalCut.Anchored n)
    (hbd : b < d) (hp : 2 ≤ p)
    (howner : p ∣ n-b) (hcandidate : p ∣ n-d) :
    d ∉ CausalCut.Anchored n := by
  intro hd
  have heq := CausalCut.unique_divisor n (CausalCut.Anchored n)
    (CausalCut.scan_compatible n [0] (List.range n |>.drop 1)
      (by simp [CausalCut.Compatible])) p hp b hb d hd howner hcandidate
  omega

/-- Exact multi-prime height on a *real* accepted owner, not
an abstract independent list of prime labels. -/
theorem owner_witness_product_height (n b Q : Nat) (ps : List Nat)
    (_hb : b ∈ CausalCut.Anchored n)
    (hbn : b < n)
    (hpair : ps.Pairwise Nat.Coprime)
    (hfactor : ∀ p ∈ ps, p ∣ n-b)
    (hmin : ∀ p ∈ ps, Q ≤ p) :
    ps.prod ∣ n-b ∧ Q^ps.length ≤ n-b := by
  have hprod := PrimeCapacity.factors_product_dvd (n-b) ps hpair hfactor
  have hle := Nat.le_of_dvd (by omega : 0 < n-b) hprod
  have hminprod := PrimeCapacity.product_minimum Q ps hmin
  exact ⟨hprod, Nat.le_trans hminprod hle⟩

#print axioms blocking_prime_divides_gap
#print axioms repeated_blocker_spacing
#print axioms repeated_blocker_minimum_gap
#print axioms odd_blocker_twice_spacing
#print axioms owner_blocks_later_candidate
#print axioms owner_witness_product_height
end ChronologicalCover
