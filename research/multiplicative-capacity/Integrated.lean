import Cut
import Capacity

namespace PrimeCapacity

/-- Arithmetic, checkable predicate on a proposed (factor, deadline).
The prime itself need not be declared Prime: pairwise coprimality is
carried separately, so the statement also applies to composite factors. -/
def CertifiedDeadline (n Q : Nat) (x : Nat × Nat) : Prop :=
  x.2 ∈ (List.range n |>.drop 1) ∧
  2 ≤ x.1 ∧
  x.1 ∣ n - x.2 ∧
  ¬ x.1 ∣ n ∧
  (∀ g : Nat, 2 ≤ g → g ∣ n-x.2 → g ≤ x.2 → x.1 ∣ g) ∧
  Q ≤ x.1

/-- The multiplicative capacity of actual greedy owners gives a
finite reciprocal-cost theorem directly from arithmetic certificates.
There is no oracle assumption about the owner map: factor_deadline_anchored
supplies it, and the map is eliminated from the conclusion. -/
theorem certified_deadline_mass
    (n Q R K : Nat) (claims : List (Nat × Nat))
    (hQ : 0 < Q) (hheight : n < Q^(R+1))
    (hpair : claims.Pairwise (fun x y => Nat.Coprime x.1 y.1))
    (hcert : ∀ x ∈ claims, CertifiedDeadline n Q x) :
    (claims.map (fun x => K / x.2)).sum ≤
      R * CausalCut.scaledWeight K (CausalCut.Anchored n) := by
  classical
  let assign : Nat × Nat → Nat := fun x =>
    if hx : x ∈ claims then
      Classical.choose (CausalCut.factor_deadline_anchored n x.2 x.1
        (hcert x hx).1
        (hcert x hx).2.1
        (hcert x hx).2.2.1
        (hcert x hx).2.2.2.2.1)
    else 0
  have hspec (x : Nat × Nat) (hx : x ∈ claims) :
      assign x ∈ CausalCut.Anchored n ∧
      assign x ≤ x.2 ∧ x.1 ∣ n - assign x := by
    dsimp [assign]
    rw [dite_eq_left hx]
    exact Classical.choose_spec (CausalCut.factor_deadline_anchored n x.2 x.1
      (hcert x hx).1 (hcert x hx).2.1
      (hcert x hx).2.2.1 (hcert x hx).2.2.2.2.1)
  have howner : ∀ x ∈ claims, assign x ∈ CausalCut.Anchored n :=
    fun x hx => (hspec x hx).1
  have hpositive : ∀ x ∈ claims, 0 < assign x := by
    intro x hx
    have hnon := (hcert x hx).2.2.2.1
    have hdiv := (hspec x hx).2.2
    by_cases hc : assign x = 0
    · rw [hc] at hdiv
      exact False.elim (hnon (by simpa using hdiv))
    · omega
  have hunder : ∀ x ∈ claims, assign x < n := by
    intro x hx
    have hb : x.2 < n :=
      List.mem_range.mp (List.mem_of_mem_drop (hcert x hx).1)
    exact Nat.lt_of_le_of_lt (hspec x hx).2.1 hb
  have hdeadline : ∀ x ∈ claims, assign x ≤ x.2 :=
    fun x hx => (hspec x hx).2.1
  have hdiv : ∀ x ∈ claims, x.1 ∣ n - assign x :=
    fun x hx => (hspec x hx).2.2
  have hmin : ∀ x ∈ claims, Q ≤ x.1 :=
    fun x hx => (hcert x hx).2.2.2.2.2
  have hbound := factor_deadline_mass_budget n K Q R
    (CausalCut.Anchored n) claims assign hQ hheight hpair
    howner hpositive hunder hdeadline hdiv hmin
  exact hbound

#print axioms certified_deadline_mass

end PrimeCapacity

namespace PrimeCapacity

/-- All distinct large-factor deadlines can be charged additively:
if Q² > n, no accepted translate can acquire two factors ≥ Q. -/
theorem large_factor_mass_additive
    (n Q K : Nat) (claims : List (Nat × Nat))
    (hQ : 0 < Q) (hheight : n < Q^2)
    (hpair : claims.Pairwise (fun x y => Nat.Coprime x.1 y.1))
    (hcert : ∀ x ∈ claims, CertifiedDeadline n Q x) :
    (claims.map (fun x => K / x.2)).sum ≤
      CausalCut.scaledWeight K (CausalCut.Anchored n) := by
  simpa only [Nat.reduceAdd, Nat.one_mul] using
    certified_deadline_mass n Q 1 K claims hQ hheight hpair hcert

#print axioms large_factor_mass_additive

/-- At cube-root height Q³>n, at most two pairwise-coprime
deadline factors can be acquired at one selected offset. -/
theorem cuberoot_factor_mass_two_charge
    (n Q K : Nat) (claims : List (Nat × Nat))
    (hQ : 0 < Q) (hheight : n < Q^3)
    (hpair : claims.Pairwise (fun x y => Nat.Coprime x.1 y.1))
    (hcert : ∀ x ∈ claims, CertifiedDeadline n Q x) :
    (claims.map (fun x => K / x.2)).sum ≤
      2 * CausalCut.scaledWeight K (CausalCut.Anchored n) := by
  simpa only [Nat.reduceAdd] using
    certified_deadline_mass n Q 2 K claims hQ hheight hpair hcert

#print axioms cuberoot_factor_mass_two_charge

end PrimeCapacity

namespace PrimeCapacity

/-- Genuine obstruction to removing multiplicity loss. For n=7,
the eligible factors 2 and 3 are both acquired at offset 1, and
charging each full 1/b twice would exceed the entire actual
anchored greedy reciprocal cost. -/
theorem additive_charge_counterexample :
    let claims : List (Nat × Nat) := [(2,1),(3,1)]
    claims.Pairwise (fun x y => Nat.Coprime x.1 y.1) ∧
    (∀ x ∈ claims, CertifiedDeadline 7 2 x) ∧
    CausalCut.scaledWeight 120 (CausalCut.Anchored 7) <
      (claims.map (fun x => 120 / x.2)).sum := by
  dsimp
  refine ⟨by decide, ?_, by decide⟩
  intro x hx
  simp at hx
  rcases hx with rfl | rfl
  · refine ⟨by decide, by decide, by decide, by decide, ?_, by decide⟩
    intro g hg _ hle
    omega
  · refine ⟨by decide, by decide, by decide, by decide, ?_, by decide⟩
    intro g hg _ hle
    omega

#print axioms additive_charge_counterexample

end PrimeCapacity
