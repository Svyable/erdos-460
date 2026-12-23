import Mathlib

namespace PrimeShellPath

/-- Offset form of the forced-rough predicate. -/
def RoughOffset (n a : ℕ) : Prop :=
  0 < a ∧ a < n ∧ ∀ q : ℕ, q.Prime → q ≤ a → ¬ q ∣ n-a

/-- Exact finite residue test under a centered modular profile. -/
theorem rough_iff_residue_avoidance {n c a : ℕ} (ha : 0<a) (han : a<n)
    (hprofile : ∀ q : ℕ, q.Prime → q ≤ a → n%q = c%q) :
    RoughOffset n a ↔ ∀ q : ℕ, q.Prime → q ≤ a → a%q ≠ c%q := by
  constructor
  · intro hr q hq hqa he
    have hmod : a ≡ n [MOD q] := he.trans (hprofile q hq hqa).symm
    exact hr.2.2 q hq hqa ((Nat.modEq_iff_dvd' han.le).mp hmod)
  · intro hr
    refine ⟨ha,han,?_⟩
    intro q hq hqa hd
    have hmod := (Nat.modEq_iff_dvd' han.le).mpr hd
    exact hr q hq hqa (hmod.trans (hprofile q hq hqa))

/-- For a prime affine carrier p ↦ mp+s, primality and roughness
exclude the two residue conditions used in the upper sieve. -/
theorem affine_rough_residue_avoidance {n m s p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hqp : q<p)
    (hqa : q ≤ m * p + s) (hr : RoughOffset n (m * p + s)) :
    p%q ≠ 0 ∧ (m * p + s)%q ≠ n%q := by
  constructor
  · intro he
    have hd := Nat.dvd_of_mod_eq_zero he
    have hh := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
    omega
  · intro he
    have hmod : m * p + s ≡ n [MOD q] := he
    exact hr.2.2 q hq hqa ((Nat.modEq_iff_dvd' hr.2.1.le).mp hmod)

/-- A centered fixed multiplier with a shared small prime is impossible,
even before using analytic sieve estimates. -/
theorem centered_multiplier_blocked {M m c p q : ℕ}
    (hq : q.Prime) (hqm : q∣m) (hqM : q∣M) (hqa : q ≤ m * p + c) :
    ¬ RoughOffset (M+c) (m * p + c) := by
  intro hr
  have hsub : M+c-(m * p + c) = M - m * p := by omega
  have hd : q ∣ M - m * p := Nat.dvd_sub hqM (dvd_mul_of_dvd_left hqm p)
  exact hr.2.2 q hq hqa (hsub.symm ▸ hd)

/-- In the centered profile M+2, any prime offset in the primorial
range is rough exactly at p=3. The global limiting tail bound requires
the separate analytic argument. -/
theorem center_two_small_prime_iff {M y p : ℕ}
    (_hM : 1≤M) (hy : 3≤y) (hp : p.Prime) (hpy : p≤y)
    (hpn : p<M+2)
    (hprofile : ∀ q : ℕ, q.Prime → q≤y → q∣M) :
    RoughOffset (M+2) p ↔ p=3 := by
  constructor
  · intro hr
    by_contra hne
    by_cases h2 : p=2
    · subst p
      have hd : 2∣M := hprofile 2 Nat.prime_two (by omega)
      exact hr.2.2 2 Nat.prime_two (by omega) (by simpa using hd)
    · have hge : 2≤p-2 := by have := hp.two_le; omega
      let q := (p-2).minFac
      have hq : q.Prime := Nat.minFac_prime (by omega)
      have hqle : q≤p-2 := Nat.minFac_le (by omega)
      have hqd : q∣p-2 := Nat.minFac_dvd _
      have hqM : q∣M := hprofile q hq (by omega)
      have he : M+2-p = M-(p-2) := by omega
      exact hr.2.2 q hq (by omega) (he.symm ▸ Nat.dvd_sub hqM hqd)
  · intro he
    subst p
    refine ⟨by omega,hpn,?_⟩
    intro q hq hq3 hd
    have hqM : q∣M := hprofile q hq (by omega)
    have hsub : M+2-3 = M-1 := by omega
    rw [hsub] at hd
    have h1 := Nat.dvd_sub hqM hd
    have he : M-(M-1)=1 := by omega
    rw [he] at h1
    have hh := Nat.le_of_dvd (by decide : 0<1) h1
    have := hq.two_le
    omega

end PrimeShellPath

#print axioms PrimeShellPath.rough_iff_residue_avoidance
#print axioms PrimeShellPath.affine_rough_residue_avoidance
#print axioms PrimeShellPath.centered_multiplier_blocked
#print axioms PrimeShellPath.center_two_small_prime_iff
