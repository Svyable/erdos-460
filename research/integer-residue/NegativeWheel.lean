import AnchorPerturbation

set_option autoImplicit false
set_option warningAsError true

namespace Erdos460.NegativeWheel
open Acquisition IntegerResidue

/-- All nonexceptional small prime residues agree with the negative integer
-r. The fixed positive wheel M records precisely the exceptional primes:
none of them may divide n+r. The cutoff controls primes, not only offsets. -/
def Agreement (n r M D : Nat) : Prop :=
  0 < M ∧ Nat.Coprime (n+r) M ∧
    ∀ q, Prime q → q ≤ D → ¬ q ∣ M → q ∣ n+r

private theorem prime_dvd_product {p a b : Nat} (hp : Prime p)
    (hd : p ∣ a*b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · have hc : Nat.Coprime p a := by
      change Nat.gcd p a = 1
      rcases hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a) with h|h
      · exact h
      · exact False.elim (ha (h ▸ Nat.gcd_dvd_right p a))
    exact Or.inr (hc.dvd_of_dvd_mul_left hd)

/-- A permitted candidate with just one possible small blocking prime
supplies a selected owner of that prime, possibly before the candidate. -/
theorem restricted_unique_prime_owner {n d p : Nat} {F S : Nat → Prop}
    (hg : Restricted n F S) (hd : d < n) (hf : F d)
    (hpd : p ∣ n-d)
    (hu : ∀ q, Prime q → q ≤ d → q ∣ n-d → q=p) :
    ∃ e, e ≤ d ∧ S e ∧ p ∣ n-e := by
  classical
  by_cases hs : S d
  · exact ⟨d,Nat.le_refl _,hs,hpd⟩
  · have hex : ∃ e, e<d ∧ S e ∧ ¬ Nat.Coprime (n-d) (n-e) := by
      by_cases h : ∃ e, e<d ∧ S e ∧ ¬ Nat.Coprime (n-d) (n-e)
      · exact h
      · exfalso
        apply hs
        apply (hg d).mpr
        refine ⟨hd,hf,?_⟩
        intro e he hse
        by_cases hc : Nat.Coprime (n-d) (n-e)
        · exact hc
        · exact False.elim (h ⟨e,he,hse,hc⟩)
    obtain ⟨e,he,hse,hc⟩ := hex
    have hexq : ∃ q, Prime q ∧ q ∣ n-d ∧ q ∣ n-e := by
      by_cases h : ∃ q, Prime q ∧ q ∣ n-d ∧ q ∣ n-e
      · exact h
      · exfalso
        apply hc
        apply (coprime_iff_no_common_prime (by omega : 0<n-d)).mpr
        intro q hq hqd hqe
        exact h ⟨q,hq,hqd,hqe⟩
    obtain ⟨q,hq,hqd,hqe⟩ := hexq
    have hgap := prime_conflict_gap he hd hqd hqe
    have hle := Nat.le_of_dvd (by omega : 0<d-e) hgap
    have heq := hu q hq (by omega) hqd
    subst q
    exact ⟨e,by omega,hse,hqe⟩

/-- The candidate M*p-r supplies a positive selected owner k*p-r,
with 1 <= k <= M. Requiring M*p <= D keeps p inside the agreement
cutoff even when M=1 and the candidate lies strictly below p. -/
theorem restricted_prime_owner {n r M D p : Nat} {F S : Nat → Prop}
    (hg : Restricted n F S) (hw : Agreement n r M D)
    (hr : 0 < r) (hp : Prime p) (hrp : r < p) (hMp : M < p)
    (hD : M*p ≤ D) (hn : D < n) (hf : F (M*p-r)) :
    ∃ e k, S e ∧ 0<e ∧ e<n ∧ 0<k ∧ k≤M ∧
      e+r=k*p ∧ e≤M*p-r := by
  obtain ⟨hM,hcop,hagree⟩ := hw
  have hpm : ¬ p ∣ M := by
    intro hd
    have := Nat.le_of_dvd hM hd
    omega
  have hpMp : p ≤ M*p := by
    simpa using Nat.mul_le_mul_right p (show 1≤M by omega)
  have hpr : p ∣ n+r := hagree p hp (by omega) hpm
  have hdn : M*p-r<n := by omega
  have hpd : p ∣ n-(M*p-r) := by
    have hh := Nat.dvd_sub hpr (Nat.dvd_mul_left p M)
    rwa [show n+r-M*p=n-(M*p-r) by omega] at hh
  have hu (q : Nat) (hq : Prime q) (hql : q≤M*p-r)
      (hqd : q ∣ n-(M*p-r)) : q=p := by
    have hqm : ¬ q ∣ M := by
      intro hqm
      have hqmp : q ∣ M*p := Nat.dvd_trans hqm (Nat.dvd_mul_right M p)
      have hh := Nat.dvd_add hqd hqmp
      rw [show n-(M*p-r)+M*p=n+r by omega] at hh
      exact Nat.not_coprime_of_dvd_of_dvd hq.1 hh hqm hcop
    have hqr := hagree q hq (by omega) hqm
    have hqmp := Nat.dvd_sub hqr hqd
    rw [show n+r-(n-(M*p-r))=M*p by omega] at hqmp
    rcases prime_dvd_product hq hqmp with h|h
    · exact False.elim (hqm h)
    · rcases hp.2 q h with h|h
      · have := hq.1
        omega
      · exact h
  obtain ⟨e,he,hse,hpe⟩ := restricted_unique_prime_owner hg hdn hf hpd hu
  have hen : e<n := by omega
  have hdiv := Nat.dvd_sub hpr hpe
  rw [show n+r-(n-e)=e+r by omega] at hdiv
  have hple := Nat.le_of_dvd (by omega : 0<e+r) hdiv
  have hep : 0<e := by omega
  obtain ⟨k,hk⟩ := hdiv
  have heq : e+r=k*p := by simpa [Nat.mul_comm] using hk
  have hkpos : 0<k := by
    by_cases h0 : k=0
    · simp [h0] at heq
      omega
    · omega
  have hkM : k≤M := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0<p)
    omega
  exact ⟨e,k,hse,hep,hen,hkpos,hkM,heq,he⟩

theorem greedy_restricted {n : Nat} {S : Nat → Prop}
    (hg : Greedy n S) : Restricted n (fun _ => True) S := by
  intro d
  simpa only [true_and] using hg d

theorem prime_owner {n r M D p : Nat} {S : Nat → Prop}
    (hg : Greedy n S) (hw : Agreement n r M D)
    (hr : 0<r) (hp : Prime p) (hrp : r<p) (hMp : M<p)
    (hD : M*p≤D) (hn : D<n) :
    ∃ e k, S e ∧ 0<e ∧ e<n ∧ 0<k ∧ k≤M ∧
      e+r=k*p ∧ e≤M*p-r :=
  restricted_prime_owner (greedy_restricted hg) hw hr hp hrp hMp hD hn trivial

/-- Distinct large primes cannot share one selected witness: its multiplier
is smaller than every source prime. This is independent of any owner choice. -/
theorem factor_injective {M p q i j : Nat}
    (hp : Prime p) (hq : Prime q) (hMp : M<p)
    (hj : 0<j) (hjM : j≤M) (he : i*p=j*q) : p=q := by
  have hdiv : p ∣ j*q := by rw [←he]; exact Nat.dvd_mul_left p i
  rcases prime_dvd_product hp hdiv with h|h
  · have := Nat.le_of_dvd hj h
    omega
  · rcases hq.2 p h with h|h
    · have := hp.1
      omega
    · exact h

/-- The witness is the actual canonical owner from the anchored greedy
ledger. Its positivity excludes the uncharged anchor exactly. -/
theorem canonical_owner {n r M D p : Nat} {S : Nat → Prop}
    (hg : Greedy n S) (hw : Agreement n r M D)
    (hr : 0<r) (hp : Prime p) (hrp : r<p) (hMp : M<p)
    (hD : M*p≤D) (hn : D<n) :
    ∃ k, S (owner n S p) ∧ 0<owner n S p ∧ owner n S p<n ∧
      0<k ∧ k≤M ∧ owner n S p+r=k*p ∧ owner n S p≤M*p-r := by
  obtain ⟨e,k,hse,he0,hen,hk0,hkM,heq,heb⟩ :=
    prime_owner hg hw hr hp hrp hMp hD hn
  have hpm : ¬ p ∣ M := by
    intro h
    have := Nat.le_of_dvd hw.1 h
    omega
  have hpMp : p≤M*p := by
    simpa using Nat.mul_le_mul_right p (show 1≤M by have := hw.1; omega)
  have hpr := hw.2.2 p hp (by omega) hpm
  have her : p ∣ e+r := by rw [heq]; exact Nat.dvd_mul_left p k
  have hpe := Nat.dvd_sub hpr her
  rw [show n+r-(e+r)=n-e by omega] at hpe
  have heowner := (owner_spec hg hp hen).mpr ⟨hse,hpe⟩
  refine ⟨k,?_⟩
  rw [heowner]
  exact ⟨hse,he0,hen,hk0,hkM,heq,heb⟩

theorem canonical_owner_injective {n r M D p q : Nat} {S : Nat → Prop}
    (hg : Greedy n S) (hw : Agreement n r M D) (hr : 0<r)
    (hp : Prime p) (hq : Prime q) (hrp : r<p) (hrq : r<q)
    (hMp : M<p) (hMq : M<q) (hpD : M*p≤D) (hqD : M*q≤D)
    (hn : D<n) (he : owner n S p=owner n S q) : p=q := by
  obtain ⟨i,_,_,_,_,_,hei,_⟩ := canonical_owner hg hw hr hp hrp hMp hpD hn
  obtain ⟨j,_,_,_,hj,hjM,hej,_⟩ := canonical_owner hg hw hr hq hrq hMq hqD hn
  exact factor_injective hp hq hMp hj hjM (by omega)

/-- With no exceptional primes, the canonical owner is the candidate itself. -/
theorem unit_wheel_owner {n r D p : Nat} {S : Nat → Prop}
    (hg : Greedy n S) (hw : Agreement n r 1 D)
    (hr : 0<r) (hp : Prime p) (hrp : r<p) (hpD : p≤D) (hn : D<n) :
    owner n S p=p-r ∧ S (p-r) := by
  obtain ⟨k,hs,_,_,hk,hkM,heq,_⟩ :=
    canonical_owner hg hw hr hp hrp (by have := hp.1; omega) (by simpa using hpD) hn
  have hk1 : k=1 := by omega
  simp only [hk1,Nat.one_mul] at heq
  have he : owner n S p=p-r := by omega
  exact ⟨he,he ▸ hs⟩

end Erdos460.NegativeWheel

#print axioms Erdos460.NegativeWheel.restricted_unique_prime_owner
#print axioms Erdos460.NegativeWheel.restricted_prime_owner
#print axioms Erdos460.NegativeWheel.prime_owner
#print axioms Erdos460.NegativeWheel.factor_injective
#print axioms Erdos460.NegativeWheel.canonical_owner
#print axioms Erdos460.NegativeWheel.canonical_owner_injective
#print axioms Erdos460.NegativeWheel.unit_wheel_owner
