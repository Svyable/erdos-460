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

namespace PrimeShellPath

/-- A centered primorial lift replays the entire short-center rough prefix,
not just the set of prime offsets. -/
theorem rough_center_prefix_lift {M y c a : ℕ} (ha : 0<a) (hac : a<c) (hcy : c≤y)
    (hprofile : ∀ q : ℕ, q.Prime → q≤y → q∣M) :
    RoughOffset (M+c) a ↔ RoughOffset c a := by
  have hnc : a<M+c := by omega
  have hmod : ∀ q : ℕ, q.Prime → q≤a → (M+c)%q=c%q := by
    intro q hq hqa
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (hprofile q hq (by omega)),zero_add,Nat.mod_mod]
  rw [rough_iff_residue_avoidance ha hnc hmod,
    rough_iff_residue_avoidance ha hac (fun _ _ _ => rfl)]

/-- All intermediate offsets between the unit carrier and the wheel cutoff
are blocked, uniformly as the center grows. -/
theorem rough_center_intermediate_blocked {M y c u : ℕ} (hu : 2≤u) (huy : u≤y)
    (hprofile : ∀ q : ℕ, q.Prime → q≤y → q∣M) :
    ¬ RoughOffset (M+c) (u+c) := by
  let q := u.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hqu : q≤u := Nat.minFac_le (by omega)
  simpa using (centered_multiplier_blocked (m:=u) (p:=1) (c:=c) hq (Nat.minFac_dvd _)
    (hprofile q hq (hqu.trans huy)) (by omega))

/-- The shifted unit is a rough mark while the wheel covers the center. -/
theorem rough_center_unit {M y c : ℕ} (hM : 1<M) (hcy : c+1≤y)
    (hprofile : ∀ q : ℕ, q.Prime → q≤y → q∣M) :
    RoughOffset (M+c) (c+1) := by
  refine ⟨by omega,by omega,?_⟩
  intro q hq hqa hd
  have hqM := hprofile q hq (hqa.trans hcy)
  have he : M+c-(c+1)=M-1 := by omega
  rw [he] at hd
  have h := Nat.dvd_sub hqM hd
  have hsub : M-(M-1)=1 := by omega
  rw [hsub] at h
  exact hq.not_dvd_one h

/-- On the same actual translate M-u, increasing the center can only
remove rough tail marks. -/
theorem rough_center_tail_mono {M c d u : ℕ} (hcd : c≤d) (hc : 0<u+c)
    (hr : RoughOffset (M+d) (u+d)) :
    RoughOffset (M+c) (u+c) := by
  refine ⟨hc,by have := hr.2.1; omega,?_⟩
  intro q hq hqa hd
  have he : M+c-(u+c)=M+d-(u+d) := by omega
  exact hr.2.2 q hq (by omega) (he ▸ hd)

/-- Any late rough mark lost when the center advances is paid for by a
prime divisor of an intermediate actual endpoint. The payment prime
is uniquely placed as p=u+s with c<s≤d. -/
theorem rough_center_tail_loss {M c d u : ℕ} (hcd : c≤d)
    (hr : RoughOffset (M+c) (u+c)) (hn : ¬ RoughOffset (M+d) (u+d)) :
    ∃ p s : ℕ, p.Prime ∧ c<s ∧ s≤d ∧ p=u+s ∧ p∣M+s := by
  have hbad : ¬ ∀ q : ℕ, q.Prime → q≤u+d → ¬ q∣M+d-(u+d) := by
    intro h
    exact hn ⟨by have := hr.1; omega,by have := hr.2.1; omega,h⟩
  push_neg at hbad
  obtain ⟨p,hp,hple,hd⟩ := hbad
  have he : M+d-(u+d)=M+c-(u+c) := by omega
  rw [he] at hd
  have hpgt : u+c<p := by
    by_contra h
    exact hr.2.2 p hp (by omega) hd
  let s := p-u
  have hs : p=u+s := by dsimp [s]; omega
  have hdiv : p∣M-u := by
    have he' : M+c-(u+c)=M-u := by omega
    rwa [he'] at hd
  refine ⟨p,s,hp,by dsimp [s]; omega,by dsimp [s]; omega,hs,?_⟩
  have he'' : M+s=(M-u)+p := by have := hr.2.1; omega
  rw [he'']
  exact dvd_add hdiv (dvd_refl p)

end PrimeShellPath

#print axioms PrimeShellPath.rough_center_prefix_lift
#print axioms PrimeShellPath.rough_center_intermediate_blocked
#print axioms PrimeShellPath.rough_center_unit
#print axioms PrimeShellPath.rough_center_tail_mono
#print axioms PrimeShellPath.rough_center_tail_loss
