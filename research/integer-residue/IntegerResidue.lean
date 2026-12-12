import AcquisitionFixedPoint
import Lean.Elab.Tactic.Omega

namespace Erdos460.IntegerResidue
open Acquisition

/-- Agreement with a nonnegative integer residue through the prefix. -/
def PositiveAgreement (n r D : Nat) : Prop :=
  r ≤ n ∧ ∀ q, Prime q → q ≤ D → q ∣ n-r

/-- Agreement with the negative residue -r through the prefix. -/
def NegativeAgreement (n r D : Nat) : Prop :=
  ∀ q, Prime q → q ≤ D → q ∣ n+r

theorem prime_conflict_gap {n d e q : Nat}
    (hed : e < d) (hdn : d < n)
    (hqd : q ∣ n-d) (hqe : q ∣ n-e) :
    q ∣ d-e := by
  have h := Nat.dvd_sub hqe hqd
  rwa [show n-e-(n-d)=d-e by omega] at h

theorem positive_residue_rejected {n r D : Nat} {S : Nat → Prop}
    (hg : Greedy n S) (h : PositiveAgreement n r D)
    (hr : 1 < r) (hrD : r ≤ D) (hrn : r < n) :
    ¬ S r := by
  intro hs
  obtain ⟨q,hq,hqr⟩ := prime_factor hr
  have hql := Nat.le_of_dvd (by omega : 0 < r) hqr
  have hqnr := h.2 q hq (by omega)
  have hqn : q ∣ n := by
    have he := Nat.dvd_add hqnr hqr
    rwa [show n-r+r=n by have := h.1; omega] at he
  have hcop := ((hg r).mp hs).2 0 (by omega) (greedy_zero hg (by omega))
  exact Nat.not_coprime_of_dvd_of_dvd hq.1 hqnr (by simpa using hqn) hcop

/-- A positive shift r>=2 forces all offsets r+p for primes p>r
inside the residue agreement range. This is a statement about the
actual greedy process, not merely eligibility or roughness. -/
theorem positive_prime_offset {n r D p : Nat} {S : Nat → Prop}
    (hg : Greedy n S) (h : PositiveAgreement n r D)
    (hr : 1 < r) (hp : Prime p) (hrp : r < p)
    (hD : r+p ≤ D) (hn : r+p < n) :
    S (r+p) := by
  apply (hg _).mpr
  refine ⟨hn,?_⟩
  intro e he hs
  apply (coprime_iff_no_common_prime (by omega : 0 < n-(r+p))).mpr
  intro q hq hqd hqe
  have hgap := prime_conflict_gap he hn hqd hqe
  have hql := Nat.le_of_dvd (by omega : 0 < r+p-e) hgap
  have hqr := h.2 q hq (by omega)
  have hqp := Nat.dvd_sub hqr hqd
  rw [show n-r-(n-(r+p))=p by omega] at hqp
  have hqeq : q=p := by
    rcases hp.2 q hqp with h1|h1
    · have := hq.1
      omega
    · exact h1
  subst q
  obtain ⟨k,hk⟩ := hgap
  have hk1 : 0 < k := by
    by_cases hk0 : k=0
    · simp [hk0] at hk
      omega
    · omega
  have hk2 : k=1 := by
    by_cases h1 : k=1
    · exact h1
    · have hm : p*2 ≤ p*k := Nat.mul_le_mul_left p (by omega)
      omega
  have her : e=r := by simp [hk2] at hk; omega
  subst e
  exact positive_residue_rejected hg h hr (by omega) (by omega) hs

/-- Negative integer residues force p-r by the rough condition itself. -/
theorem negative_prime_offset {n r D p : Nat} {S : Nat → Prop}
    (hg : Greedy n S) (h : NegativeAgreement n r D)
    (hr : 0 < r) (hp : Prime p) (hrp : r < p)
    (hD : p-r ≤ D) (hn : p-r < n) :
    S (p-r) := by
  apply (hg _).mpr
  refine ⟨hn,?_⟩
  intro e he hs
  apply (coprime_iff_no_common_prime (by omega : 0 < n-(p-r))).mpr
  intro q hq hqd hqe
  have hgap := prime_conflict_gap he hn hqd hqe
  have hql := Nat.le_of_dvd (by omega : 0 < p-r-e) hgap
  have hqr := h q hq (by omega)
  have hqp := Nat.dvd_sub hqr hqd
  rw [show n+r-(n-(p-r))=p by omega] at hqp
  rcases hp.2 q hqp with h1|h1
  · have := hq.1
    omega
  · omega

theorem one_selected {n : Nat} {S : Nat → Prop}
    (hg : Greedy n S) (hn : 1<n) : S 1 := by
  apply (hg 1).mpr
  refine ⟨hn,?_⟩
  intro e he _
  have he0 : e=0 := by omega
  subst e
  apply (coprime_iff_no_common_prime (by omega : 0 < n-1)).mpr
  intro q hq hqd hqe
  have hgap := prime_conflict_gap (by omega : 0<1) hn hqd hqe
  have hle := Nat.le_of_dvd (by decide : 0<1-0) hgap
  have := hq.1
  omega

/-- Residues 0 and 1 are the exceptions. Their fixed prefixes contain
no positive selected offsets beyond 1 and 2 respectively. -/
theorem zero_residue_prefix {n D d : Nat} {S : Nat → Prop}
    (hg : Greedy n S) (h : PositiveAgreement n 0 D)
    (hd : 1<d) (hD : d≤D) (hn : d<n) : ¬ S d := by
  intro hs
  obtain ⟨q,hq,hqd⟩ := prime_factor hd
  have hql := Nat.le_of_dvd (by omega : 0<d) hqd
  have hqn : q∣n := by simpa using h.2 q hq (by omega)
  have hqnd := Nat.dvd_sub hqn hqd
  have hc := ((hg d).mp hs).2 0 (by omega) (greedy_zero hg (by omega))
  exact Nat.not_coprime_of_dvd_of_dvd hq.1 hqnd (by simpa using hqn) hc

theorem one_residue_prefix {n D d : Nat} {S : Nat → Prop}
    (hg : Greedy n S) (h : PositiveAgreement n 1 D)
    (hd : 2<d) (hD : d-1≤D) (hn : d<n) : ¬ S d := by
  intro hs
  obtain ⟨q,hq,hqd⟩ := prime_factor (by omega : 1<d-1)
  have hql := Nat.le_of_dvd (by omega : 0<d-1) hqd
  have hqn := h.2 q hq (by omega)
  have hqnd := Nat.dvd_sub hqn hqd
  rw [show n-1-(d-1)=n-d by omega] at hqnd
  have hc := ((hg d).mp hs).2 1 (by omega) (one_selected hg (by omega))
  exact Nat.not_coprime_of_dvd_of_dvd hq.1 hqnd hqn hc

end Erdos460.IntegerResidue

#print axioms Erdos460.IntegerResidue.positive_prime_offset
#print axioms Erdos460.IntegerResidue.negative_prime_offset
#print axioms Erdos460.IntegerResidue.zero_residue_prefix
#print axioms Erdos460.IntegerResidue.one_residue_prefix
