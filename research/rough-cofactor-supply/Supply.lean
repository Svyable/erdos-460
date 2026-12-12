import Cut
import Capacity
import Integrated

namespace PrimeCapacity

/-- Trial-division prime property, sufficient for the proof;
a core-only formulation that needs no Mathlib primes API. -/
def Atomic (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ g : Nat, 2 ≤ g → g ∣ p → g = p

/-- All nontrivial divisors of a cofactor exceed the deadline. -/
def CofactorRough (b q : Nat) : Prop :=
  ∀ g : Nat, 2 ≤ g → g ∣ q → b < g

/-- Key semiprime/cofactor lemma: if n-b = p*q,
p is atomic and q has no divisor 2..b,
any divisor 2..b of n-b must be p.
This discharges the previous abstract local-factor hypothesis. -/
theorem atomic_rough_small_divisor
    (n b p q : Nat)
    (hfact : n-b = p*q)
    (hprime : Atomic p)
    (hrough : CofactorRough b q) :
    ∀ g : Nat, 2 ≤ g → g ∣ n-b → g ≤ b → p ∣ g := by
  intro g hg hdiv hle
  have hgc : Nat.Coprime g q := by
    apply Classical.byContradiction
    intro hn
    have hpos : 0 < Nat.gcd g q :=
      Nat.gcd_pos_of_pos_left q (by omega)
    have hge : 2 ≤ Nat.gcd g q := by omega
    have hq : b < Nat.gcd g q :=
      hrough (Nat.gcd g q) hge (Nat.gcd_dvd_right _ _)
    have hle' : Nat.gcd g q ≤ g :=
      Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)
    omega
  have hgp : g ∣ p :=
    hgc.dvd_of_dvd_mul_right (by simpa [hfact] using hdiv)
  have heq : g = p := hprime.2 g hg hgp
  rw [heq]
  exact Nat.dvd_refl _


/-- A fully arithmetic, concrete source of prime deadlines,
independent of the greedy history. -/
def RoughProductDeadline (n Q : Nat) (x : Nat × Nat) : Prop :=
  x.2 ∈ (List.range n |>.drop 1) ∧
  ¬ x.1 ∣ n ∧ Q ≤ x.1 ∧ Atomic x.1 ∧
  ∃ q : Nat, n-x.2 = x.1*q ∧ CofactorRough x.2 q

theorem rough_product_certified (n Q : Nat) (x : Nat × Nat)
    (h : RoughProductDeadline n Q x) :
    CertifiedDeadline n Q x := by
  obtain ⟨hb, hnot, hmin, hprime, q, hfact, hrough⟩ := h
  refine ⟨hb, hprime.1, ?_, hnot, ?_, hmin⟩
  · rw [hfact]
    exact Nat.dvd_mul_right _ _
  · exact atomic_rough_small_divisor n x.2 x.1 q hfact hprime hrough

/-- A composite cofactor that is prime is automatically rough below b,
provided it exceeds b. -/
theorem atomic_cofactor_rough (b q : Nat)
    (hq : Atomic q) (hbound : b < q) :
    CofactorRough b q := by
  intro g hg hd
  have heq := hq.2 g hg hd
  omega

/-- All-n finite reciprocal bound from explicitly checkable
rough-cofactor arithmetic certificates, without a supplied owner map. -/
theorem rough_product_mass
    (n Q R K : Nat) (claims : List (Nat × Nat))
    (hQ : 0 < Q) (hheight : n < Q^(R+1))
    (hpair : claims.Pairwise (fun x y => Nat.Coprime x.1 y.1))
    (hcert : ∀ x ∈ claims, RoughProductDeadline n Q x) :
    (claims.map (fun x => K / x.2)).sum ≤
      R * CausalCut.scaledWeight K (CausalCut.Anchored n) := by
  exact certified_deadline_mass n Q R K claims hQ hheight hpair
    (fun x hx => rough_product_certified n Q x (hcert x hx))

#print axioms atomic_rough_small_divisor
#print axioms atomic_cofactor_rough
#print axioms rough_product_certified
#print axioms rough_product_mass

end PrimeCapacity
