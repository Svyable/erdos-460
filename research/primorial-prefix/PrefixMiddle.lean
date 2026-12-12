import Multiple

namespace PrimeCapacity

/-- The exact executable primorial has no accepted offsets 2..Y. -/
theorem primorial_no_early_owners (Y c : Nat)
    (hc : c ∈ CausalCut.Anchored (CausalCut.primorial Y))
    (hcle : c ≤ Y) :
    c = 0 ∨ c = 1 :=
  primorial_multiple_no_early_owners
    (CausalCut.primorial Y) Y c (Nat.dvd_refl _) hc hcle

/-- Every atomic factor not dividing the primorial is >Y. -/
theorem atomic_unowned_is_large (Y p : Nat)
    (hp : Atomic p) (hnot : ¬ p ∣ CausalCut.primorial Y) : Y < p := by
  by_cases hy : Y < p
  · exact hy
  · exact False.elim (hnot (atomic_divides_primorial Y p hp (by omega)))

/-- No residue assumption: p does not divide n-1, n=P(Y).
This permits n%p between 2 and Y, previously excluded. -/
theorem primorial_certified_middle_owner
    (Y Q : Nat) (x : Nat × Nat)
    (hcert : CertifiedDeadline (CausalCut.primorial Y) Q x)
    (hnot1 : ¬ x.1 ∣ CausalCut.primorial Y - 1)
    (hsq : x.2*x.2 < CausalCut.primorial Y) :
    ∃ c ∈ CausalCut.Middle (CausalCut.primorial Y) Y,
      0 < c ∧ c ≤ x.2 ∧
      c < CausalCut.primorial Y ∧
      x.1 ∣ CausalCut.primorial Y - c :=
  primorial_multiple_certified_middle_owner
    (CausalCut.primorial Y) Y Q x (Nat.dvd_refl _) hcert hnot1 hsq

/-- Aggregate deadline charging at the exact primorial. -/
theorem primorial_certified_middle_mass
    (Y Q R K : Nat) (claims : List (Nat × Nat))
    (hQ : 0 < Q)
    (hheight : CausalCut.primorial Y < Q^(R+1))
    (hpair : claims.Pairwise (fun x y => Nat.Coprime x.1 y.1))
    (hcert : ∀ x ∈ claims,
      CertifiedDeadline (CausalCut.primorial Y) Q x ∧
      ¬ x.1 ∣ CausalCut.primorial Y - 1 ∧
      x.2*x.2 < CausalCut.primorial Y) :
    (claims.map (fun x => K / x.2)).sum ≤
      R * CausalCut.scaledWeight K
        (CausalCut.Middle (CausalCut.primorial Y) Y) :=
  primorial_multiple_certified_middle_mass
    (CausalCut.primorial Y) Y Q R K claims (Nat.dvd_refl _)
    hQ hheight hpair hcert

/-- Concrete rough-product supply, unrestricted n mod p. -/
theorem primorial_rough_product_middle_mass
    (Y Q R K : Nat) (claims : List (Nat × Nat))
    (hQ : 0 < Q)
    (hheight : CausalCut.primorial Y < Q^(R+1))
    (hpair : claims.Pairwise (fun x y => Nat.Coprime x.1 y.1))
    (hcert : ∀ x ∈ claims,
      RoughProductDeadline (CausalCut.primorial Y) Q x ∧
      ¬ x.1 ∣ CausalCut.primorial Y - 1 ∧
      x.2*x.2 < CausalCut.primorial Y) :
    (claims.map (fun x => K / x.2)).sum ≤
      R * CausalCut.scaledWeight K
        (CausalCut.Middle (CausalCut.primorial Y) Y) := by
  apply primorial_certified_middle_mass Y Q R K claims hQ hheight hpair
  intro x hx
  obtain ⟨h,hnot1,hsq⟩ := hcert x hx
  exact ⟨rough_product_certified _ _ _ h,hnot1,hsq⟩

#print axioms primorial_no_early_owners
#print axioms atomic_unowned_is_large
#print axioms primorial_certified_middle_owner
#print axioms primorial_certified_middle_mass
#print axioms primorial_rough_product_middle_mass
end PrimeCapacity
