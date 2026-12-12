import Finite

open scoped BigOperators
namespace Erdos460.ModularDeadline
open Erdos460

/-- Earlier selected values (larger translates) and the anchor are unavailable. -/
def Live (n : ℕ) (A : Finset ℕ) (m x : ℕ) : Prop :=
  Nat.Coprime x n ∧ ∀ z ∈ A, m < z → Nat.Coprime x z

/-- At a selected value m the largest available positive integer is m. -/
theorem suffix_max {n m : ℕ} {A : Finset ℕ}
    (hG : Greedy true n A) (hm : m ∈ A) :
    Live n A m m ∧ ∀ x : ℕ, 0 < x → x ≤ n → Live n A m x → x ≤ m := by
  have hi := Finset.mem_Ico.mp (hG.1.1 hm)
  refine ⟨⟨hG.2.1 m hm rfl, ?_⟩, ?_⟩
  · intro z hz hmz
    exact hG.1.2 hm hz (by omega)
  · intro x hxpos hxn hl
    by_contra h
    have hmx : m < x := by omega
    have hxlt : x < n := by
      by_contra hn
      have he : x = n := by omega
      have hh : Nat.gcd x n = 1 := hl.1
      rw [he, Nat.gcd_self] at hh
      omega
    have hxA := hG.2.2 x (Finset.mem_Ico.mpr ⟨by omega, hxlt⟩)
      (fun _ => hl.1) (fun z hz hxz => hl.2 z hz (by omega))
    have hh : Nat.gcd x x = 1 := hl.2 x hxA hmx
    rw [Nat.gcd_self] at hh
    omega

theorem blocked {n x : ℕ} {A : Finset ℕ}
    (hG : Greedy true n A) (hx : x ∈ Finset.Ico 1 n) (hxA : x ∉ A) :
    ∃ q : ℕ, q.Prime ∧ q ∣ x ∧
      (q ∣ n ∨ ∃ z ∈ A, x < z ∧ q ∣ z) := by
  classical
  by_cases hc : Nat.Coprime x n
  · by_contra h
    apply hxA
    apply hG.2.2 x hx (fun _ => hc)
    intro z hz hxz
    by_contra hz'
    obtain ⟨q,hq,hqx,hqz⟩ := Nat.Prime.not_coprime_iff_dvd.mp hz'
    exact h ⟨q,hq,hqx,Or.inr ⟨z,hz,hxz,hqz⟩⟩
  · obtain ⟨q,hq,hqx,hqn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    exact ⟨q,hq,hqx,Or.inl hqn⟩

/-- A larger multiple of a nontrivial divisor of m is blocked from outside
the entire prime support of m. This is a backward quotient constraint. -/
theorem quotient_shadow {n m d k : ℕ} {A : Finset ℕ}
    (hG : Greedy true n A) (hm : m ∈ A) (hd : 1 < d) (hdm : d ∣ m)
    (hx : m < d*k) (hxn : d*k < n) :
    ∃ q : ℕ, q.Prime ∧ q ∣ k ∧ ¬ q ∣ m ∧
      (q ∣ n ∨ ∃ z ∈ A, d*k < z ∧ q ∣ z) := by
  have hp : d.minFac.Prime := Nat.minFac_prime (by omega : d ≠ 1)
  have hpd := Nat.minFac_dvd d
  have hpm := hpd.trans hdm
  have hpx : d.minFac ∣ d*k := dvd_mul_of_dvd_left hpd k
  have hxA : d*k ∉ A := by
    intro hmem
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨d.minFac,hp,hpm,hpx⟩)
      (hG.1.2 hm hmem (by omega))
  obtain ⟨q,hq,hqx,hw⟩ := blocked hG
    (Finset.mem_Ico.mpr ⟨by omega,hxn⟩) hxA
  have hqm : ¬ q ∣ m := by
    intro h
    rcases hw with hn | ⟨z,hz,hxz,hqz⟩
    · exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,h,hn⟩)
        (hG.2.1 m hm rfl)
    · exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,h,hqz⟩)
        (hG.1.2 hm hz (by omega))
  have hqk : q ∣ k := (hq.dvd_mul.mp hqx).resolve_left
    (fun h => hqm (h.trans hdm))
  exact ⟨q,hq,hqk,hqm,hw⟩

private theorem prime_eq_of_dvd {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h : p ∣ q) : p = q := by
  rcases (Nat.dvd_prime hq).mp h with he | he
  · exact (hp.ne_one he).elim
  · exact he

/-- A prime in a quotient shadow must have been claimed strictly earlier
than the corresponding positive offset, unless claimed at the anchor. -/
theorem prime_shadow_deadline {n m d q : ℕ} {A : Finset ℕ}
    (hG : Greedy true n A) (hm : m ∈ A) (hd : 1 < d) (hdm : d ∣ m)
    (hq : q.Prime) (hx : m < d*q) (hxn : d*q < n) (hqn : ¬ q ∣ n) :
    ∃ z ∈ A, d*q < z ∧ q ∣ z ∧ q ≤ n-d*q := by
  obtain ⟨r,hr,hrq,_,hw⟩ := quotient_shadow hG hm hd hdm hx hxn
  have he := prime_eq_of_dvd hr hq hrq
  subst r
  obtain ⟨z,hz,hxz,hqz⟩ := hw.resolve_left hqn
  have hzlt := (Finset.mem_Ico.mp (hG.1.1 hz)).2
  have hdvd : q ∣ z - d*q := Nat.dvd_sub hqz (dvd_mul_left q d)
  have hle := Nat.le_of_dvd (by omega : 0 < z-d*q) hdvd
  exact ⟨z,hz,hxz,hqz,by omega⟩

/-- A deadline generated directly from the input, with no history data.
If no small prime divides the translate, every prime factor is urgent.
If exactly one small prime divides it, that prime is urgent. -/
structure Demand (n p a : ℕ) : Prop where
  pos : 0 < a
  lt : a < n
  prime : p.Prime
  factor : p ∣ n-a
  not_anchor : ¬ p ∣ n
  unique : ∀ q : ℕ, q.Prime → q ∣ n-a → q ≤ a → q = p

theorem demand_owner {n p a : ℕ} {A : Finset ℕ}
    (hG : Greedy true n A) (hD : Demand n p a) :
    ∃ z ∈ A, n-a ≤ z ∧ p ∣ z := by
  have ha := hD.pos
  have han := hD.lt
  by_cases hm : n-a ∈ A
  · exact ⟨n-a,hm,le_rfl,hD.factor⟩
  obtain ⟨q,hq,hqm,hw⟩ := blocked hG
    (Finset.mem_Ico.mpr ⟨by omega,by omega⟩) hm
  rcases hw with hqn | ⟨z,hz,hmz,hqz⟩
  · have hd : q ∣ a := by
      have h := Nat.dvd_sub hqn hqm
      rwa [show n-(n-a) = a by omega] at h
    have he := hD.unique q hq hqm (Nat.le_of_dvd ha hd)
    subst q
    exact (hD.not_anchor hqn).elim
  · have hzlt := (Finset.mem_Ico.mp (hG.1.1 hz)).2
    have hd := Nat.dvd_sub hqz hqm
    have hle := Nat.le_of_dvd (by omega : 0 < z-(n-a)) hd
    have he := hD.unique q hq hqm (by omega)
    subst q
    exact ⟨z,hz,by omega,hqz⟩

/-- Least positive offset residue; n itself is the excluded zero translate. -/
def rho (n M : ℕ) : ℕ := 1 + (n-1) % M

theorem rho_le_offset {n z M : ℕ} (hz : z < n) (hM : M ∣ z) :
    rho n M ≤ n-z := by
  have hzero : z % M = 0 := Nat.dvd_iff_mod_eq_zero.mp hM
  have he : n-1 = z+(n-z-1) := by omega
  have hmod : (n-1)%M = (n-z-1)%M := by
    rw [he,Nat.add_mod,hzero,zero_add,Nat.mod_mod]
  have hle := Nat.mod_le (n-z-1) M
  unfold rho
  omega

/-- Distinct primes at a shared positive owner require a simultaneous
product residue to lie within BOTH deadlines. -/
theorem shared_owner_rho {n z p q : ℕ}
    (hz : z < n) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpz : p ∣ z) (hqz : q ∣ z) : rho n (p*q) ≤ n-z := by
  obtain ⟨k,hk⟩ := hpz
  have hqmul : q ∣ p*k := hk ▸ hqz
  have hqk := (hq.dvd_mul.mp hqmul).resolve_left
    (fun h => hpq (prime_eq_of_dvd hq hp h).symm)
  obtain ⟨l,hl⟩ := hqk
  apply rho_le_offset hz
  exact ⟨l,by rw [hk,hl,Nat.mul_assoc]⟩

/-- Weighted clique bound. Every deadline in Q is valid in the SAME n;
the residue incompatibility guarantees distinct positive selected owners. -/
theorem deadline_charge {n : ℕ} {A Q : Finset ℕ} (a : ℕ → ℕ)
    (hG : Greedy true n A) (hD : ∀ p ∈ Q, Demand n p (a p))
    (hgap : ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q →
      min (a p) (a q) < rho n (p*q)) :
    (∑ p ∈ Q, 1/(a p : ℝ)) ≤ weight n A := by
  classical
  have hex : ∀ p ∈ Q, ∃ z ∈ A, n-a p ≤ z ∧ p ∣ z :=
    fun p hp => demand_owner hG (hD p hp)
  let z : ℕ → ℕ := fun p => if hp : p ∈ Q then Classical.choose (hex p hp) else 0
  have hz : ∀ p ∈ Q, z p ∈ A ∧ n-a p ≤ z p ∧ p ∣ z p := by
    intro p hp
    simpa [z,hp] using Classical.choose_spec (hex p hp)
  have hi : Set.InjOn z Q := by
    intro p hp q hq he
    change p ∈ Q at hp
    change q ∈ Q at hq
    by_contra hne
    have hpz := hz p hp
    have hqz := hz q hq
    have hpD := hD p hp
    have hqD := hD q hq
    have hzlt := (Finset.mem_Ico.mp (hG.1.1 hpz.1)).2
    have hqz' : q ∣ z p := he.symm ▸ hqz.2.2
    have hres := shared_owner_rho hzlt hpD.prime hqD.prime hne hpz.2.2 hqz'
    have ha := hpD.lt
    have hb := hqD.lt
    have hpa : n-z p ≤ a p := by omega
    have hqa : n-z p ≤ a q := by omega
    exact (not_le_of_gt (hgap p hp q hq hne)) (hres.trans (le_min hpa hqa))
  have hsub : Q.image z ⊆ A := by
    intro v hv
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hv
    exact (hz p hp).1
  calc
    (∑ p ∈ Q, 1/(a p : ℝ)) ≤ ∑ p ∈ Q, 1/((n-z p : ℕ) : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      have hzp := hz p hp
      have hlt := (Finset.mem_Ico.mp (hG.1.1 hzp.1)).2
      have ha := (hD p hp).lt
      apply one_div_le_one_div_of_le
      · exact_mod_cast (by omega : 0 < n-z p)
      · exact_mod_cast (by omega : n-z p ≤ a p)
    _ = ∑ v ∈ Q.image z, 1/((n-v : ℕ) : ℝ) := by
      rw [Finset.sum_image hi]
    _ ≤ weight n A := by
      unfold weight
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)

/-- Direct finite scan for small, kernel-reduced regression examples. -/
def scan (n : ℕ) : List ℕ :=
  (List.range n).foldl (fun bs a =>
    if bs.all (fun b => Nat.gcd (n-a) (n-b) == 1) then bs ++ [a] else bs) []

example : scan 2 = [0,1] := by decide
example : scan 8 = [0,1,3,5,7] := by decide
example : scan 11 = [0,1,2,4,10] := by decide
example : scan 19 = [0,1,2,6,8,12,14,18] := by decide
example : scan 20 = [0,1,3,7,9,11,13,19] := by decide
example : rho 11 6 = 5 := by decide
example : rho 12 6 = 6 := by decide

#print axioms suffix_max
#print axioms blocked
#print axioms quotient_shadow
#print axioms prime_shadow_deadline
#print axioms demand_owner
#print axioms rho_le_offset
#print axioms shared_owner_rho
#print axioms deadline_charge

end Erdos460.ModularDeadline
