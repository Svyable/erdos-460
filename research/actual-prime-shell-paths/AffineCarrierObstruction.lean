import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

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
  push Not at hbad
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


namespace PrimeShellPath

open Finset
open scoped BigOperators

/-- A large prime can pay at only one center in a short window. -/
theorem center_payment_shift_unique {M c d y p s t : ℕ}
    (hwidth : d-c≤y) (hp : y<p)
    (hs : c<s ∧ s≤d) (ht : c<t ∧ t≤d)
    (hps : p∣M+s) (hpt : p∣M+t) : s=t := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have hh := Nat.dvd_sub hpt hps
    have he : M+t-(M+s)=t-s := by omega
    rw [he] at hh
    have hle := Nat.le_of_dvd (by omega : 0<t-s) hh
    omega
  · have hh := Nat.dvd_sub hps hpt
    have he : M+s-(M+t)=s-t := by omega
    rw [he] at hh
    have hle := Nat.le_of_dvd (by omega : 0<s-t) hh
    omega

set_option maxHeartbeats 2000000 in
/-- All lost actual tail marks can be paid by distinct primes dividing
the product of the intervening endpoints. This is a single global
prime inventory, not one independently charged inventory per endpoint. -/
theorem rough_center_global_payment {M y c d : ℕ} (hM : 0<M)
    (hcd : c≤d) (hdy : d≤y)
    (U : Finset ℕ)
    (hU : ∀ u∈U, y<u ∧ RoughOffset (M+c) (u+c) ∧
      ¬ RoughOffset (M+d) (u+d)) :
    ∃ F : Finset ℕ,
      (∀ p∈F, y<p ∧ p.Prime ∧ p∣((Finset.Ioc c d).prod (fun s : ℕ => M+s))) ∧
      (∏ p∈F,p) ∣ ((Finset.Ioc c d).prod (fun s : ℕ => M+s)) ∧
      (∑ u∈U,1/((u+c:ℕ):ℝ)) ≤ 2*(∑ p∈F,1/(p:ℝ)) := by
  classical
  have hpacket (u : ℕ) (hu : u∈U) := rough_center_tail_loss hcd (hU u hu).2.1 (hU u hu).2.2
  let f (u : ℕ) := if hu : u∈U then Classical.choose (hpacket u hu) else 0
  have hf (u : ℕ) (hu : u∈U) : (f u).Prime ∧
      ∃ s, c<s ∧ s≤d ∧ f u=u+s ∧ f u∣M+s := by
    obtain ⟨s,hp,hs,hsd,he,hd⟩ := Classical.choose_spec (hpacket u hu)
    simpa only [f,dite_eq_left hu] using And.intro hp (Exists.intro s ⟨hs,hsd,he,hd⟩)
  have hfy (u : ℕ) (hu : u∈U) : y<f u := by
    obtain ⟨s,_,_,he,_⟩ := (hf u hu).2
    have := (hU u hu).1
    omega
  have hinj : Set.InjOn f ↑U := by
    intro u hu v hv he
    obtain ⟨s,hs,hsd,he1,hd1⟩ := (hf u hu).2
    obtain ⟨t,ht,htd,he2,hd2⟩ := (hf v hv).2
    have hst : s=t := center_payment_shift_unique (by omega : d-c≤y) (hfy u hu)
      ⟨hs,hsd⟩ ⟨ht,htd⟩ hd1 (he.symm ▸ hd2)
    omega
  let F := U.image f
  let P : ℕ := (Finset.Ioc c d).prod (fun s : ℕ => M+s)
  have hP : 0<P := by
    exact Finset.prod_pos (s := Finset.Ioc c d) (f := fun s : ℕ => M+s) (fun s _ => by omega)
  have hF : ∀ p∈F, y<p ∧ p.Prime ∧ p∣P := by
    intro p hp
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨s,hs,hsd,_,hd⟩ := (hf u hu).2
    refine ⟨hfy u hu,(hf u hu).1,?_⟩
    have hv : f u ∣ (Finset.Ioc c d).prod (fun s : ℕ => M+s) :=
      dvd_trans hd (Finset.dvd_prod_of_mem (fun s : ℕ => M+s) (Finset.mem_Ioc.mpr ⟨hs,hsd⟩))
    exact hv
  have hsub : F⊆P.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨(hF p hp).2.1,(hF p hp).2.2,ne_of_gt hP⟩
  have hdiv : (∏ p∈F,p)∣P :=
    dvd_trans (prod_dvd_prod_of_subset _ _ _ hsub) (Nat.prod_primeFactors_dvd _)
  refine ⟨F,hF,hdiv,?_⟩
  calc
    _ ≤ ∑ u∈U,2*(1/(f u:ℝ)) := by
      apply Finset.sum_le_sum
      intro u hu
      obtain ⟨s,_,hsd,he,_⟩ := (hf u hu).2
      have huy := (hU u hu).1
      have hfp : 0<(f u:ℝ) := by exact_mod_cast (show 0<f u by have := hfy u hu; omega)
      have hup : 0<((u+c:ℕ):ℝ) := by exact_mod_cast (show 0<u+c by omega)
      rw [mul_one_div]
      apply (div_le_div_iff₀ hup hfp).mpr
      simp only [one_mul]
      exact_mod_cast (show f u≤2*(u+c) by omega)
    _ = 2*(∑ u∈U,1/(f u:ℝ)) := by rw [Finset.mul_sum]
    _ = _ := by
      have hs : (U.image f).sum (fun p : ℕ => (1:ℝ)/(p:ℝ)) =
          U.sum (fun u : ℕ => (1:ℝ)/(f u:ℝ)) := Finset.sum_image hinj
      exact congrArg (fun z : ℝ => 2*z) hs.symm

end PrimeShellPath

#print axioms PrimeShellPath.center_payment_shift_unique
#print axioms PrimeShellPath.rough_center_global_payment
