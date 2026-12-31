import Finite.Core
import BridgeGeometry
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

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


/-- Weak duality for a finite weighted covering problem. Each demand is assigned
one actual owner. Nonnegative charges allow unused feasible incidences. -/
theorem finite_cover_charge {P B : Finset ℕ} (R : ℕ → ℕ → Prop) [DecidableRel R]
    (charge cost : ℕ → ℝ)
    (hnon : ∀ p ∈ P, 0 ≤ charge p)
    (hex : ∀ p ∈ P, ∃ z ∈ B, R p z)
    (hcap : ∀ z ∈ B, (∑ p ∈ P.filter (fun p => R p z), charge p) ≤ cost z) :
    (∑ p ∈ P, charge p) ≤ ∑ z ∈ B, cost z := by
  classical
  let f : ℕ → ℕ := fun p => if hp : p ∈ P then Classical.choose (hex p hp) else 0
  have hf : ∀ p ∈ P, f p ∈ B ∧ R p (f p) := by
    intro p hp
    simpa [f, hp] using Classical.choose_spec (hex p hp)
  calc
    (∑ p ∈ P, charge p) = ∑ z ∈ B, ∑ p ∈ P.filter (fun p => f p = z), charge p :=
      (Finset.sum_fiberwise_of_maps_to (fun p hp => (hf p hp).1) charge).symm
    _ ≤ ∑ z ∈ B, ∑ p ∈ P.filter (fun p => R p z), charge p := by
      apply Finset.sum_le_sum
      intro z hz
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        obtain ⟨hpP, he⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨hpP, he ▸ (hf p hpP).2⟩
      · intro p hp _
        exact hnon p (Finset.mem_filter.mp hp).1
    _ ≤ ∑ z ∈ B, cost z := Finset.sum_le_sum hcap

/-- The terminal translate 1 is always selected, contributing 1/(n-1). -/
theorem terminal_selected {n : ℕ} {A : Finset ℕ}
    (hn : 2 ≤ n) (hG : Greedy true n A) : 1 ∈ A := by
  apply hG.2.2 1 (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
  · intro _
    simp
  · intro b hb h
    simp

/-- Capacity at each arithmetically feasible, anchor-compatible owner.
This permits shared owners and charges all simultaneous incidences once. -/
theorem deadline_fibre_charge {n : ℕ} {A Q : Finset ℕ}
    (a : ℕ → ℕ) (charge : ℕ → ℝ)
    (hn : 2 ≤ n) (hG : Greedy true n A)
    (hD : ∀ p ∈ Q, Demand n p (a p))
    (hnon : ∀ p ∈ Q, 0 ≤ charge p)
    (hcap : ∀ z : ℕ, 1 < z → z < n → Nat.Coprime z n →
      (∑ p ∈ Q.filter (fun p => n-a p ≤ z ∧ p ∣ z), charge p) ≤
        1 / ((n-z : ℕ) : ℝ)) :
    (∑ p ∈ Q, charge p) + 1 / ((n-1 : ℕ) : ℝ) ≤ weight n A := by
  classical
  have hex : ∀ p ∈ Q, ∃ z ∈ A.erase 1, n-a p ≤ z ∧ p ∣ z := by
    intro p hp
    obtain ⟨z, hz, hbefore, hdiv⟩ := demand_owner hG (hD p hp)
    have hzpos := (Finset.mem_Ico.mp (hG.1.1 hz)).1
    have hple := Nat.le_of_dvd (by omega : 0 < z) hdiv
    have hp2 := (hD p hp).prime.two_le
    have hz1 : z ≠ 1 := by omega
    exact ⟨z, Finset.mem_erase.mpr ⟨hz1, hz⟩, hbefore, hdiv⟩
  have hbase : (∑ p ∈ Q, charge p) ≤
      ∑ z ∈ A.erase 1, 1 / ((n-z : ℕ) : ℝ) := by
    refine finite_cover_charge (P := Q) (B := A.erase 1)
      (fun p z => n-a p ≤ z ∧ p ∣ z) charge
      (fun z => 1 / ((n-z : ℕ) : ℝ)) hnon hex ?_
    intro z hz
    obtain ⟨hz1, hzA⟩ := Finset.mem_erase.mp hz
    have hzi := Finset.mem_Ico.mp (hG.1.1 hzA)
    exact hcap z (by omega) hzi.2 (hG.2.1 z hzA rfl)
  calc
    (∑ p ∈ Q, charge p) + 1 / ((n-1 : ℕ) : ℝ) ≤
        (∑ z ∈ A.erase 1, 1 / ((n-z : ℕ) : ℝ)) + 1 / ((n-1 : ℕ) : ℝ) :=
      _root_.add_le_add hbase le_rfl
    _ = weight n A := by
      unfold weight
      exact Finset.sum_erase_add A (fun z => 1 / ((n-z : ℕ) : ℝ))
        (terminal_selected hn hG)

/-- Distinct prime divisors of one translate divide it simultaneously. -/
theorem prime_product_dvd (Q : Finset ℕ) (z : ℕ) :
    (∀ p ∈ Q, p.Prime) → (∀ p ∈ Q, p ∣ z) → (∏ p ∈ Q, p) ∣ z := by
  classical
  induction Q using Finset.induction_on generalizing z with
  | empty =>
      intro hp hd
      simp
  | @insert p Q hpQ ih =>
      intro hp hd
      have hp' := hp p (Finset.mem_insert_self _ _)
      obtain ⟨k, hk⟩ := hd p (Finset.mem_insert_self _ _)
      have hQprime : ∀ q ∈ Q, q.Prime :=
        fun q hq => hp q (Finset.mem_insert_of_mem hq)
      have hkdiv : ∀ q ∈ Q, q ∣ k := by
        intro q hq
        have hqprime := hQprime q hq
        have hqmul : q ∣ p*k := hk ▸ hd q (Finset.mem_insert_of_mem hq)
        apply (hqprime.dvd_mul.mp hqmul).resolve_left
        intro hqp
        have he := prime_eq_of_dvd hqprime hp' hqp
        exact hpQ (he ▸ hq)
      obtain ⟨t, ht⟩ := ih k hQprime hkdiv
      refine ⟨t, ?_⟩
      rw [Finset.prod_insert hpQ, hk, ht, Nat.mul_assoc]

/-- The entire prime group at an owner imposes its product residue. -/
theorem group_owner_rho {n z : ℕ} {Q : Finset ℕ}
    (hz : z < n) (hp : ∀ p ∈ Q, p.Prime) (hd : ∀ p ∈ Q, p ∣ z) :
    rho n (∏ p ∈ Q, p) ≤ n-z :=
  rho_le_offset hz (prime_product_dvd Q z hp hd)

/-- A shared owner meeting every deadline must pass every group-residue bound. -/
theorem group_deadline_rho {n z : ℕ} {Q : Finset ℕ} (a : ℕ → ℕ)
    (hz : z < n) (hp : ∀ p ∈ Q, p.Prime) (hd : ∀ p ∈ Q, p ∣ z)
    (ha : ∀ p ∈ Q, a p < n) (hbefore : ∀ p ∈ Q, n-a p ≤ z) :
    ∀ p ∈ Q, rho n (∏ q ∈ Q, q) ≤ a p := by
  intro p hpQ
  have hres := group_owner_rho hz hp hd
  have hpa := ha p hpQ
  have hpb := hbefore p hpQ
  omega

/-- Every anchor-compatible candidate is selected itself or is blocked by a
strictly earlier selected translate. This keeps every multi-prime rejected row. -/
theorem candidate_owner {n x : ℕ} {A : Finset ℕ}
    (hG : Greedy true n A) (hx : x ∈ Finset.Ico 1 n)
    (hcop : Nat.Coprime x n) :
    ∃ z ∈ A, x ≤ z ∧ (x = z ∨ ¬ Nat.Coprime x z) := by
  by_cases hxA : x ∈ A
  · exact ⟨x, hxA, le_rfl, Or.inl rfl⟩
  obtain ⟨p, hp, hpx, hw⟩ := blocked hG hx hxA
  rcases hw with hpn | ⟨z, hz, hxz, hpz⟩
  · exact ((Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hpx, hpn⟩) hcop).elim
  · exact ⟨z, hz, le_of_lt hxz,
      Or.inr (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hpx, hpz⟩)⟩

/-- Under admissibility and anchor compatibility, covering every candidate
is equivalent to the full greedy condition. -/
theorem greedy_iff_candidate_cover {n : ℕ} {A : Finset ℕ}
    (hA : Admissible n A) (hanchor : ∀ z ∈ A, Nat.Coprime z n) :
    Greedy true n A ↔
      ∀ x ∈ Finset.Ico 1 n, Nat.Coprime x n →
        ∃ z ∈ A, x ≤ z ∧ (x = z ∨ ¬ Nat.Coprime x z) := by
  constructor
  · intro hG x hx hcop
    exact candidate_owner hG hx hcop
  · intro hcover
    refine ⟨hA, (fun z hz _ => hanchor z hz), ?_⟩
    intro x hx hcop hlive
    obtain ⟨z, hz, hxz, hrel⟩ := hcover x hx (hcop rfl)
    by_cases he : x = z
    · exact he.symm ▸ hz
    · have hlt : x < z := by omega
      rcases hrel with he' | hncp
      · exact (he he').elim
      · exact (hncp (hlive z hz hlt)).elim


/-- A dual covering certificate on any finite set of nonterminal candidates.
The capacity uses every genuine gcd incidence and retains the anchor filter. -/
theorem candidate_fibre_charge {n : ℕ} {A Q : Finset ℕ}
    (charge : ℕ → ℝ) (hn : 2 ≤ n) (hG : Greedy true n A)
    (hQ : ∀ x ∈ Q, 1 < x ∧ x < n ∧ Nat.Coprime x n)
    (hnon : ∀ x ∈ Q, 0 ≤ charge x)
    (hcap : ∀ z : ℕ, 1 < z → z < n → Nat.Coprime z n →
      (∑ x ∈ Q.filter (fun x => x ≤ z ∧ (x = z ∨ ¬ Nat.Coprime x z)),
        charge x) ≤ 1 / ((n-z : ℕ) : ℝ)) :
    (∑ x ∈ Q, charge x) + 1 / ((n-1 : ℕ) : ℝ) ≤ weight n A := by
  classical
  have hex : ∀ x ∈ Q, ∃ z ∈ A.erase 1,
      x ≤ z ∧ (x = z ∨ ¬ Nat.Coprime x z) := by
    intro x hx
    have hxi := hQ x hx
    obtain ⟨z, hz, hxz, hrel⟩ := candidate_owner hG
      (Finset.mem_Ico.mpr ⟨by omega, hxi.2.1⟩) hxi.2.2
    exact ⟨z, Finset.mem_erase.mpr ⟨by omega, hz⟩, hxz, hrel⟩
  have hbase : (∑ x ∈ Q, charge x) ≤
      ∑ z ∈ A.erase 1, 1 / ((n-z : ℕ) : ℝ) := by
    refine finite_cover_charge (P := Q) (B := A.erase 1)
      (fun x z => x ≤ z ∧ (x = z ∨ ¬ Nat.Coprime x z)) charge
      (fun z => 1 / ((n-z : ℕ) : ℝ)) hnon hex ?_
    intro z hz
    obtain ⟨hz1, hzA⟩ := Finset.mem_erase.mp hz
    have hzi := Finset.mem_Ico.mp (hG.1.1 hzA)
    exact hcap z (by omega) hzi.2 (hG.2.1 z hzA rfl)
  calc
    (∑ x ∈ Q, charge x) + 1 / ((n-1 : ℕ) : ℝ) ≤
        (∑ z ∈ A.erase 1, 1 / ((n-z : ℕ) : ℝ)) + 1 / ((n-1 : ℕ) : ℝ) :=
      _root_.add_le_add hbase le_rfl
    _ = weight n A := by
      unfold weight
      exact Finset.sum_erase_add A (fun z => 1 / ((n-z : ℕ) : ℝ))
        (terminal_selected hn hG)

/-- A pairwise-coprime anchor-compatible fake family missing greedy row35. -/
def fake44 : Finset ℕ := {43,41,39,37,31,29,25,23,19,17,7,1}

example : Admissible 44 fake44 := by
  unfold Admissible
  decide
example : ∀ z ∈ fake44, Nat.Coprime z 44 := by decide
example : 35 ∉ fake44 := by decide
example : Nat.Coprime 35 44 := by decide
example : ∀ z ∈ fake44, 35 < z → Nat.Coprime 35 z := by decide

theorem fake44_not_greedy : ¬ Greedy true 44 fake44 := by
  intro hG
  have h35 : 35 ∈ fake44 := hG.2.2 35 (by decide) (by decide) (by decide)
  exact (show 35 ∉ fake44 by decide) h35


/-- Weak duality with penalties for forbidden pairs of owners. An actual
owner set pays at most one endpoint penalty for each conflict edge. -/
theorem finite_conflict_cover_charge {P B : Finset ℕ} {E : Finset (ℕ × ℕ)}
    (R : ℕ → ℕ → Prop) [DecidableRel R]
    (charge cost : ℕ → ℝ) (penalty : (ℕ × ℕ) → ℝ)
    (hnon : ∀ p ∈ P, 0 ≤ charge p)
    (hpen : ∀ e ∈ E, 0 ≤ penalty e)
    (hex : ∀ p ∈ P, ∃ z ∈ B, R p z)
    (hconflict : ∀ e ∈ E, ¬ (e.1 ∈ B ∧ e.2 ∈ B))
    (hcap : ∀ z ∈ B,
      (∑ p ∈ P.filter (fun p => R p z), charge p) ≤ cost z +
        ∑ e ∈ E, ((if z = e.1 then penalty e else 0) +
          (if z = e.2 then penalty e else 0))) :
    (∑ p ∈ P, charge p) ≤ (∑ z ∈ B, cost z) + ∑ e ∈ E, penalty e := by
  classical
  have hpays : (∑ z ∈ B, ∑ e ∈ E,
      ((if z = e.1 then penalty e else 0) +
        (if z = e.2 then penalty e else 0))) ≤ ∑ e ∈ E, penalty e := by
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro e he
    have hsingle (v : ℕ) :
        (∑ z ∈ B, if z = v then penalty e else 0) =
          (if v ∈ B then penalty e else 0) := by
      by_cases hv : v ∈ B
      · rw [ite_eq_left hv, Finset.sum_eq_single v]
        · simp
        · intro z hz hne
          simp [hne]
        · intro hn
          exact (hn hv).elim
      · rw [ite_eq_right hv]
        apply Finset.sum_eq_zero
        intro z hz
        have hne : z ≠ v := by
          intro h
          exact hv (h ▸ hz)
        simp [hne]
    rw [Finset.sum_add_distrib, hsingle, hsingle]
    by_cases h1 : e.1 ∈ B
    · have h2 : e.2 ∉ B := fun h2 => hconflict e he ⟨h1, h2⟩
      simp [h1, h2]
    · by_cases h2 : e.2 ∈ B
      · simp [h1, h2]
      · simpa [h1, h2] using hpen e he
  calc
    (∑ p ∈ P, charge p) ≤ ∑ z ∈ B, (cost z +
        ∑ e ∈ E, ((if z = e.1 then penalty e else 0) +
          (if z = e.2 then penalty e else 0))) :=
      finite_cover_charge R charge _ hnon hex hcap
    _ = (∑ z ∈ B, cost z) + (∑ z ∈ B, ∑ e ∈ E,
        ((if z = e.1 then penalty e else 0) +
          (if z = e.2 then penalty e else 0))) := Finset.sum_add_distrib
    _ ≤ (∑ z ∈ B, cost z) + ∑ e ∈ E, penalty e := _root_.add_le_add le_rfl hpays

/-- The all-candidate dual strengthened by pairwise-coprimality conflicts.
Its lower-bound objective is total charge minus total penalty. -/
theorem candidate_conflict_charge {n : ℕ} {A Q : Finset ℕ}
    {E : Finset (ℕ × ℕ)} (charge : ℕ → ℝ) (penalty : (ℕ × ℕ) → ℝ)
    (hn : 2 ≤ n) (hG : Greedy true n A)
    (hQ : ∀ x ∈ Q, 1 < x ∧ x < n ∧ Nat.Coprime x n)
    (hE : ∀ e ∈ E, e.1 ≠ e.2 ∧ ¬ Nat.Coprime e.1 e.2)
    (hnon : ∀ x ∈ Q, 0 ≤ charge x)
    (hpen : ∀ e ∈ E, 0 ≤ penalty e)
    (hcap : ∀ z : ℕ, 1 < z → z < n → Nat.Coprime z n →
      (∑ x ∈ Q.filter (fun x => x ≤ z ∧ (x = z ∨ ¬ Nat.Coprime x z)),
        charge x) ≤ 1 / ((n-z : ℕ) : ℝ) +
        ∑ e ∈ E, ((if z = e.1 then penalty e else 0) +
          (if z = e.2 then penalty e else 0))) :
    (∑ x ∈ Q, charge x) + 1 / ((n-1 : ℕ) : ℝ) ≤
      weight n A + ∑ e ∈ E, penalty e := by
  classical
  have hex : ∀ x ∈ Q, ∃ z ∈ A.erase 1,
      x ≤ z ∧ (x = z ∨ ¬ Nat.Coprime x z) := by
    intro x hx
    have hxi := hQ x hx
    obtain ⟨z, hz, hxz, hrel⟩ := candidate_owner hG
      (Finset.mem_Ico.mpr ⟨by omega, hxi.2.1⟩) hxi.2.2
    exact ⟨z, Finset.mem_erase.mpr ⟨by omega, hz⟩, hxz, hrel⟩
  have hbase : (∑ x ∈ Q, charge x) ≤
      (∑ z ∈ A.erase 1, 1 / ((n-z : ℕ) : ℝ)) + ∑ e ∈ E, penalty e := by
    refine finite_conflict_cover_charge (P := Q) (B := A.erase 1) (E := E)
      (fun x z => x ≤ z ∧ (x = z ∨ ¬ Nat.Coprime x z)) charge
      (fun z => 1 / ((n-z : ℕ) : ℝ)) penalty hnon hpen hex ?_ ?_
    · intro e he hb
      have h1 := (Finset.mem_erase.mp hb.1).2
      have h2 := (Finset.mem_erase.mp hb.2).2
      exact (hE e he).2 (hG.1.2 h1 h2 (hE e he).1)
    · intro z hz
      obtain ⟨hz1, hzA⟩ := Finset.mem_erase.mp hz
      have hzi := Finset.mem_Ico.mp (hG.1.1 hzA)
      exact hcap z (by omega) hzi.2 (hG.2.1 z hzA rfl)
  have hsplit : (∑ z ∈ A.erase 1, 1 / ((n-z : ℕ) : ℝ)) +
      1 / ((n-1 : ℕ) : ℝ) = weight n A := by
    unfold weight
    exact Finset.sum_erase_add A (fun z => 1 / ((n-z : ℕ) : ℝ))
      (terminal_selected hn hG)
  calc
    (∑ x ∈ Q, charge x) + 1 / ((n-1 : ℕ) : ℝ) ≤
        ((∑ z ∈ A.erase 1, 1 / ((n-z : ℕ) : ℝ)) + ∑ e ∈ E, penalty e) +
          1 / ((n-1 : ℕ) : ℝ) := _root_.add_le_add hbase le_rfl
    _ = ((∑ z ∈ A.erase 1, 1 / ((n-z : ℕ) : ℝ)) +
        1 / ((n-1 : ℕ) : ℝ)) + ∑ e ∈ E, penalty e := by ring
    _ = weight n A + ∑ e ∈ E, penalty e := by rw [hsplit]

/-- A possible owner must meet every independent deadline for every prime
it would claim. Source rows need not satisfy this owner-column predicate. -/
def Timely (n z : ℕ) : Prop :=
  ∀ p a : ℕ, Demand n p a → p ∣ z → n-a ≤ z

/-- Prime ownership is unique in an admissible greedy history, so an actual
selected owner meets all independent deadlines of all its prime factors. -/
theorem selected_timely {n z : ℕ} {A : Finset ℕ}
    (hG : Greedy true n A) (hz : z ∈ A) : Timely n z := by
  intro p a hD hpz
  obtain ⟨w, hw, hbefore, hpw⟩ := demand_owner hG hD
  have he : z = w := by
    by_contra hne
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hD.prime, hpz, hpw⟩)
      (hG.1.2 hz hw hne)
  exact he.symm ▸ hbefore

/-- Every prime factor of the first positive translate is due at offset 1. -/
theorem first_demand {n p : ℕ} (hn : 2 ≤ n)
    (hp : p.Prime) (hdiv : p ∣ n-1) : Demand n p 1 := by
  refine ⟨by omega, by omega, hp, hdiv, ?_, ?_⟩
  · intro hpn
    have hd : p ∣ 1 := by
      have hd' := Nat.dvd_sub hpn hdiv
      simpa [show n-(n-1) = 1 by omega] using hd'
    have hle := Nat.le_of_dvd (by decide : 0 < 1) hd
    have htwo := hp.two_le
    omega
  · intro q hq _ hq1
    have htwo := hq.two_le
    omega

/-- Among timely owner columns, the first positive translate has no
conflict with any later column. Source rows are not removed by this fact. -/
theorem timely_coprime_first {n z : ℕ} (hn : 2 ≤ n)
    (hz : z < n-1) (ht : Timely n z) : Nat.Coprime z (n-1) := by
  by_contra h
  obtain ⟨p, hp, hpz, hpf⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have hbefore := ht p 1 (first_demand hn hp hpf) hpz
  omega

/-- Combine all candidate rows and pairwise owner conflicts while imposing
capacities only on owner slots that meet every prime deadline. -/
theorem deadline_filtered_candidate_charge {n : ℕ} {A Q : Finset ℕ}
    {E : Finset (ℕ × ℕ)} (charge : ℕ → ℝ) (penalty : (ℕ × ℕ) → ℝ)
    (hn : 2 ≤ n) (hG : Greedy true n A)
    (hQ : ∀ x ∈ Q, 1 < x ∧ x < n ∧ Nat.Coprime x n)
    (hE : ∀ e ∈ E, e.1 ≠ e.2 ∧ ¬ Nat.Coprime e.1 e.2)
    (hnon : ∀ x ∈ Q, 0 ≤ charge x)
    (hpen : ∀ e ∈ E, 0 ≤ penalty e)
    (hcap : ∀ z : ℕ, 1 < z → z < n → Nat.Coprime z n → Timely n z →
      (∑ x ∈ Q.filter (fun x => x ≤ z ∧ (x = z ∨ ¬ Nat.Coprime x z)),
        charge x) ≤ 1 / ((n-z : ℕ) : ℝ) +
        ∑ e ∈ E, ((if z = e.1 then penalty e else 0) +
          (if z = e.2 then penalty e else 0))) :
    (∑ x ∈ Q, charge x) + 1 / ((n-1 : ℕ) : ℝ) ≤
      weight n A + ∑ e ∈ E, penalty e := by
  classical
  have hex : ∀ x ∈ Q, ∃ z ∈ A.erase 1,
      x ≤ z ∧ (x = z ∨ ¬ Nat.Coprime x z) := by
    intro x hx
    have hxi := hQ x hx
    obtain ⟨z, hz, hxz, hrel⟩ := candidate_owner hG
      (Finset.mem_Ico.mpr ⟨by omega, hxi.2.1⟩) hxi.2.2
    exact ⟨z, Finset.mem_erase.mpr ⟨by omega, hz⟩, hxz, hrel⟩
  have hbase : (∑ x ∈ Q, charge x) ≤
      (∑ z ∈ A.erase 1, 1 / ((n-z : ℕ) : ℝ)) + ∑ e ∈ E, penalty e := by
    refine finite_conflict_cover_charge (P := Q) (B := A.erase 1) (E := E)
      (fun x z => x ≤ z ∧ (x = z ∨ ¬ Nat.Coprime x z)) charge
      (fun z => 1 / ((n-z : ℕ) : ℝ)) penalty hnon hpen hex ?_ ?_
    · intro e he hb
      have h1 := (Finset.mem_erase.mp hb.1).2
      have h2 := (Finset.mem_erase.mp hb.2).2
      exact (hE e he).2 (hG.1.2 h1 h2 (hE e he).1)
    · intro z hz
      obtain ⟨hz1, hzA⟩ := Finset.mem_erase.mp hz
      have hzi := Finset.mem_Ico.mp (hG.1.1 hzA)
      exact hcap z (by omega) hzi.2 (hG.2.1 z hzA rfl) (selected_timely hG hzA)
  have hsplit : (∑ z ∈ A.erase 1, 1 / ((n-z : ℕ) : ℝ)) +
      1 / ((n-1 : ℕ) : ℝ) = weight n A := by
    unfold weight
    exact Finset.sum_erase_add A (fun z => 1 / ((n-z : ℕ) : ℝ))
      (terminal_selected hn hG)
  calc
    (∑ x ∈ Q, charge x) + 1 / ((n-1 : ℕ) : ℝ) ≤
        ((∑ z ∈ A.erase 1, 1 / ((n-z : ℕ) : ℝ)) + ∑ e ∈ E, penalty e) +
          1 / ((n-1 : ℕ) : ℝ) := _root_.add_le_add hbase le_rfl
    _ = ((∑ z ∈ A.erase 1, 1 / ((n-z : ℕ) : ℝ)) +
        1 / ((n-1 : ℕ) : ℝ)) + ∑ e ∈ E, penalty e := by ring
    _ = weight n A + ∑ e ∈ E, penalty e := by rw [hsplit]


example : Demand 353 2 1 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro q hq _ hqa
  have htwo := hq.two_le
  omega

/-- The cheaper unfiltered cover at n=353 uses an already impossible owner.
The n=3771 replay shows why the remaining conflict constraints still matter. -/
example : ¬ Timely 353 340 := by
  intro h
  have hD : Demand 353 2 1 := by
    refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
    intro q hq _ hqa
    have htwo := hq.two_le
    omega
  have hh := h 2 1 hD (by decide : 2 ∣ 340)
  omega

/-- Each prime factor of a nonterminal rough translate has its deadline at
that translate's own offset. No assumption about an actual history is needed. -/
theorem rough_demand {n x p : ℕ}
    (hx : 1 < x) (hxn : x < n) (hr : Rough x (n-x))
    (hp : p.Prime) (hpx : p ∣ x) : Demand n p (n-x) := by
  have hrough : ∀ q : ℕ, q.Prime → q ∣ x → n-x < q :=
    hr.resolve_left (by omega : x ≠ 1)
  have hsub : n-(n-x) = x := by omega
  refine ⟨by omega, by omega, hp, ?_, ?_, ?_⟩
  · simpa [hsub] using hpx
  · intro hpn
    have hd : p ∣ n-x := Nat.dvd_sub hpn hpx
    have hle := Nat.le_of_dvd (by omega : 0 < n-x) hd
    have hbig := hrough p hp hpx
    omega
  · intro q hq hdiv hsmall
    have hqx : q ∣ x := by simpa [hsub] using hdiv
    have hbig := hrough q hq hqx
    omega

/-- Rough translates themselves meet every independent prime deadline,
without an assumed or constructed greedy history. -/
theorem rough_timely {n x : ℕ}
    (hx : 1 < x) (hxn : x < n) (hr : Rough x (n-x)) :
    Timely n x := by
  intro p a hD hpx
  by_contra h
  have hlt : x < n-a := by omega
  have hd : p ∣ (n-a)-x := Nat.dvd_sub hD.factor hpx
  have hle := Nat.le_of_dvd (by omega : 0 < (n-a)-x) hd
  have hrough : ∀ q : ℕ, q.Prime → q ∣ x → n-x < q :=
    hr.resolve_left (by omega : x ≠ 1)
  have hbig := hrough p hD.prime hpx
  omega

/-- A rough translate is isolated among distinct timely owner slots.
The lower bound `1 < z` is unnecessary: timeliness plus a common prime
already excludes every smaller or degenerate alternative. -/
theorem rough_timely_conflict_eq {n x z : ℕ}
    (hx : 1 < x) (hxn : x < n) (hr : Rough x (n-x))
    (hzn : z < n) (ht : Timely n z)
    (hconf : ¬ Nat.Coprime x z) : x = z := by
  obtain ⟨p, hp, hpx, hpz⟩ := Nat.Prime.not_coprime_iff_dvd.mp hconf
  have hD : Demand n p (n-x) := rough_demand hx hxn hr hp hpx
  have hbefore := ht p (n-x) hD hpz
  have hxz : x ≤ z := by omega
  by_contra hne
  have hlt : x < z := by omega
  have hd : p ∣ z-x := Nat.dvd_sub hpz hpx
  have hle := Nat.le_of_dvd (by omega : 0 < z-x) hd
  have hrough : ∀ q : ℕ, q.Prime → q ∣ x → n-x < q :=
    hr.resolve_left (by omega : x ≠ 1)
  have hbig := hrough p hp hpx
  omega

theorem rough_timely_coprime_of_ne {n x z : ℕ}
    (hx : 1 < x) (hxn : x < n) (hr : Rough x (n-x))
    (hzn : z < n) (ht : Timely n z) (hne : x ≠ z) :
    Nat.Coprime x z := by
  by_contra hconf
  exact hne (rough_timely_conflict_eq hx hxn hr hzn ht hconf)


/-- Positive offsets whose translates are compatible with the fixed anchor.
The terminal offset is included. -/
def candidateOffsets (n : ℕ) : Finset ℕ :=
  (Finset.Ico 1 n).filter (fun a => Nat.Coprime (n-a) n)

/-- The offset form of a selected set given in translated coordinates. -/
def selectedOffsets (n : ℕ) (A : Finset ℕ) : Finset ℕ :=
  A.image (fun z => n-z)

/-- The accepted anchored greedy definition supplies the complete ordered
history needed by the continuous rigidity theorem. -/
theorem greedy_ordered_history {n : ℕ} {A : Finset ℕ}
    (hG : Greedy true n A) :
    OrderedGreedyHistory (candidateOffsets n) (selectedOffsets n A)
      (fun b c => ¬ Nat.Coprime (n-b) (n-c)) := by
  classical
  constructor
  · intro a ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    have hxi := Finset.mem_Ico.mp (hG.1.1 hx)
    have hdouble : n-(n-x) = x := by omega
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
    simpa only [hdouble] using hG.2.1 x hx rfl
  · intro b hb c hc hbc hconf
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hc
    have hxi := Finset.mem_Ico.mp (hG.1.1 hx)
    have hzi := Finset.mem_Ico.mp (hG.1.1 hz)
    have hxdouble : n-(n-x) = x := by omega
    have hzdouble : n-(n-z) = z := by omega
    apply hconf
    simpa only [hxdouble, hzdouble] using
      hG.1.2 hx hz (by omega : x ≠ z)
  · intro c hc hcB
    obtain ⟨hci, hcop⟩ := Finset.mem_filter.mp hc
    have hcb := Finset.mem_Ico.mp hci
    obtain ⟨z, hz, hxz, hrel⟩ := candidate_owner hG
      (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) hcop
    have hzi := Finset.mem_Ico.mp (hG.1.1 hz)
    have hne : n-c ≠ z := by
      intro he
      apply hcB
      exact Finset.mem_image.mpr ⟨z, hz, by omega⟩
    have hconf : ¬ Nat.Coprime (n-c) z := hrel.resolve_left hne
    refine ⟨n-z, Finset.mem_image.mpr ⟨z, hz, rfl⟩, by omega, ?_⟩
    intro h
    apply hconf
    simpa only [show n-(n-z) = z by omega] using h.symm

/-- The translated reciprocal sum is exactly the reciprocal sum over its
selected offsets; subtraction is injective on the admissible interval. -/
theorem weight_eq_offset_sum {n : ℕ} {A : Finset ℕ}
    (hA : Admissible n A) :
    weight n A = ∑ a ∈ selectedOffsets n A, 1 / (a : ℝ) := by
  classical
  have hinj : Set.InjOn (fun z : ℕ => n-z) (A : Set ℕ) := by
    intro x hx z hz he
    change n-x = n-z at he
    have hxi := Finset.mem_Ico.mp (hA.1 hx)
    have hzi := Finset.mem_Ico.mp (hA.1 hz)
    omega
  unfold weight selectedOffsets
  rw [Finset.sum_image hinj]

/-- A full fractional candidate history, with every pair conflict retained,
has reciprocal objective at least the actual anchored greedy sum. -/
theorem greedy_fractional_mass {n : ℕ} {A : Finset ℕ}
    (y : ℕ → ℝ) (hG : Greedy true n A)
    (hy : FractionalHistory (candidateOffsets n)
      (fun b c => ¬ Nat.Coprime (n-b) (n-c)) y) :
    weight n A ≤ ∑ a ∈ candidateOffsets n, (1 / (a : ℝ)) * y a := by
  rw [weight_eq_offset_sum hG.1]
  apply fractional_history_mass
    (fun b c => ¬ Nat.Coprime (n-b) (n-c)) y (fun a => 1 / (a : ℝ))
    (greedy_ordered_history hG) hy
  intro a ha
  exact one_div_nonneg.mpr (Nat.cast_nonneg a)

/-- The actual selected indicator is feasible and attains that lower bound. -/
theorem greedy_fractional_attained {n : ℕ} {A : Finset ℕ}
    (hG : Greedy true n A) :
    ∃ y : ℕ → ℝ,
      FractionalHistory (candidateOffsets n)
        (fun b c => ¬ Nat.Coprime (n-b) (n-c)) y ∧
      (∑ a ∈ candidateOffsets n, (1 / (a : ℝ)) * y a) = weight n A := by
  classical
  let y : ℕ → ℝ := fun a => if a ∈ selectedOffsets n A then 1 else 0
  have hord := greedy_ordered_history hG
  refine ⟨y, greedy_indicator_fractional _ hord, ?_⟩
  rw [weight_eq_offset_sum hG.1]
  calc
    (∑ a ∈ candidateOffsets n, (1 / (a : ℝ)) * y a) =
        ∑ a ∈ selectedOffsets n A, (1 / (a : ℝ)) * y a := by
      symm
      apply Finset.sum_subset hord.subset
      intro a ha hnot
      simp [y, hnot]
    _ = ∑ a ∈ selectedOffsets n A, 1 / (a : ℝ) := by
      apply Finset.sum_congr rfl
      intro a ha
      simp [y, ha]

example : candidateOffsets 0 = ∅ := by decide
example : candidateOffsets 1 = ∅ := by decide
example : candidateOffsets 2 = {1} := by decide
example : selectedOffsets 2 {1} = {1} := by decide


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


example : rho 619 (5*7) = 24 := by decide
example : rho 619 (5*11) = 14 := by decide
example : rho 619 (7*11) = 3 := by decide
example : rho 619 (5*7*11) = 234 := by decide
example : 5*7*11 < 619 := by decide
example : rho 619 (5*7) ≤ min 54 38 := by decide
example : rho 619 (5*11) ≤ min 54 36 := by decide
example : rho 619 (7*11) ≤ min 38 36 := by decide
example : min 54 (min 38 36) < rho 619 (5*7*11) := by decide
example : rho 2 (∏ p ∈ (∅ : Finset ℕ), p) = 1 := by decide
example {n z : ℕ} (hz : z < n) :
    rho n (∏ p ∈ (∅ : Finset ℕ), p) ≤ n-z := by
  apply group_owner_rho hz
  · simp
  · simp

example : (1/18 : ℚ) + 1/30 - 1/13 - 1/286 - 1/334 =
    5884/1074645 := by norm_num
example : (1/18 : ℚ) + 1/30 - 1/13 = 7/585 := by norm_num
example : Nat.gcd (353-1) (353-13) = 4 := by decide

#print axioms suffix_max
#print axioms blocked
#print axioms quotient_shadow
#print axioms prime_shadow_deadline
#print axioms demand_owner
#print axioms rho_le_offset
#print axioms shared_owner_rho
#print axioms deadline_charge

#print axioms finite_cover_charge
#print axioms terminal_selected
#print axioms deadline_fibre_charge
#print axioms prime_product_dvd
#print axioms group_owner_rho
#print axioms group_deadline_rho
#print axioms candidate_owner
#print axioms greedy_iff_candidate_cover
#print axioms candidate_fibre_charge
#print axioms fake44_not_greedy

#print axioms finite_conflict_cover_charge
#print axioms candidate_conflict_charge

#print axioms selected_timely
#print axioms first_demand
#print axioms timely_coprime_first
#print axioms deadline_filtered_candidate_charge
#print axioms rough_demand
#print axioms rough_timely
#print axioms rough_timely_conflict_eq
#print axioms rough_timely_coprime_of_ne

#print axioms greedy_ordered_history
#print axioms weight_eq_offset_sum
#print axioms greedy_fractional_mass
#print axioms greedy_fractional_attained

end Erdos460.ModularDeadline
