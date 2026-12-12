import PrefixMiddle
import Rational

namespace PrimeCapacity

/-- Exact all-anchor rational bridge when the anchor is divisible
by the primorial cutoff P(Y). -/
theorem multiple_rational_middle_charge
    (n Y Q R K : Nat) (claims : List (Nat × Nat))
    (hmultiple : CausalCut.primorial Y ∣ n)
    (hQ : 0 < Q) (hheight : n < Q^(R+1))
    (hpair : claims.Pairwise (fun x y => Nat.Coprime x.1 y.1))
    (hcert : ∀ x ∈ claims,
      CertifiedDeadline n Q x ∧
      ¬ x.1 ∣ n-1 ∧ x.2*x.2 < n) :
    (((claims.map (fun x => K / x.2)).sum : Nat) : Rat) ≤
      ((R*K : Nat) : Rat) *
        CausalCut.weight (CausalCut.Middle n Y) := by
  let xs := CausalCut.Middle n Y
  have hnat := primorial_multiple_certified_middle_mass
    n Y Q R K claims hmultiple hQ hheight hpair hcert
  have hcast : (((claims.map (fun x => K / x.2)).sum : Nat) : Rat) ≤
      ((R*CausalCut.scaledWeight K xs : Nat) : Rat) :=
    Rat.natCast_le_natCast.mpr hnat
  have hweight := CausalCut.scaledWeight_le_rat_weight K xs
  calc
    (((claims.map (fun x => K / x.2)).sum : Nat) : Rat)
        ≤ ((R*CausalCut.scaledWeight K xs : Nat) : Rat) := hcast
    _ = (R:Rat) * ((CausalCut.scaledWeight K xs : Nat) : Rat) := by simp
    _ ≤ (R:Rat) * ((K:Rat) * CausalCut.weight xs) :=
      Rat.mul_le_mul_of_nonneg_left hweight Rat.natCast_nonneg
    _ = ((R*K : Nat) : Rat) * CausalCut.weight xs := by
      simp [Rat.natCast_mul, Rat.mul_assoc]

/-- Exact-primorial specialization of the general all-anchor bridge. -/
theorem primorial_rational_middle_charge
    (Y Q R K : Nat) (claims : List (Nat × Nat))
    (hQ : 0 < Q)
    (hheight : CausalCut.primorial Y < Q^(R+1))
    (hpair : claims.Pairwise (fun x y => Nat.Coprime x.1 y.1))
    (hcert : ∀ x ∈ claims,
      CertifiedDeadline (CausalCut.primorial Y) Q x ∧
      ¬ x.1 ∣ CausalCut.primorial Y - 1 ∧
      x.2*x.2 < CausalCut.primorial Y) :
    (((claims.map (fun x => K / x.2)).sum : Nat) : Rat) ≤
      ((R*K : Nat) : Rat) *
        CausalCut.weight (CausalCut.Middle (CausalCut.primorial Y) Y) :=
  multiple_rational_middle_charge (CausalCut.primorial Y)
    Y Q R K claims (Nat.dvd_refl _) hQ hheight hpair hcert

/-- Exact analytical supply hypothesis in integer arithmetic, with
the desired arbitrary rational threshold, for primorial n=P(Y).
This is NOT asserted as true. It is the final missing quantitative
hypothesis and is deliberately kept separate from its consequence. -/
def PrimorialDeadlineSupplyDiverges : Prop :=
  ∀ C : Rat, ∃ N : Nat, ∀ Y ≥ N,
    ∃ Q R K : Nat, ∃ claims : List (Nat × Nat),
      0 < Q ∧ 0 < R ∧ 0 < K ∧
      CausalCut.primorial Y < Q^(R+1) ∧
      claims.Pairwise (fun x y => Nat.Coprime x.1 y.1) ∧
      (∀ x ∈ claims,
        CertifiedDeadline (CausalCut.primorial Y) Q x ∧
        ¬ x.1 ∣ CausalCut.primorial Y - 1 ∧
        x.2*x.2 < CausalCut.primorial Y) ∧
      C * (((R*K : Nat) : Rat)) <
        (((claims.map (fun x => K / x.2)).sum : Nat) : Rat)

/-- Correct-direction reduction: proving a uniform supply of
certified deadlines quantitatively exceeding EVERY threshold
forces the original primorial-middle reciprocal divergence. -/
theorem deadline_supply_implies_middle_divergence
    (h : PrimorialDeadlineSupplyDiverges) :
    CausalCut.PrimorialMiddleDiverges CausalCut.primorial := by
  intro C
  obtain ⟨N,hN⟩ := h C
  refine ⟨N, ?_⟩
  intro Y hY
  obtain ⟨Q,R,K,claims,hQ,hR,hK,hheight,hpair,hcert,hmass⟩ := hN Y hY
  have hcharge :=
    primorial_rational_middle_charge Y Q R K claims
      hQ hheight hpair hcert
  have hf : (0 : Rat) < ((R*K : Nat) : Rat) :=
    Rat.natCast_pos.mpr (Nat.mul_pos hR hK)
  have hlt :
      C * (((R*K : Nat) : Rat)) <
      ((R*K : Nat) : Rat) *
        CausalCut.weight (CausalCut.Middle (CausalCut.primorial Y) Y) := by
    apply (Rat.not_le).mp
    intro hbad
    exact (Rat.not_le.mpr hmass)
      (Rat.le_trans hcharge hbad)
  have hlt' :
      C * (((R*K : Nat) : Rat)) <
      CausalCut.weight (CausalCut.Middle (CausalCut.primorial Y) Y) *
        ((R*K : Nat) : Rat) := by
    simpa only [Rat.mul_comm] using hlt
  exact (Rat.mul_lt_mul_right hf).mp hlt'

/-- The Y=1 cutoff is arithmetically available for every n,
so the all-input supply predicate is not restricted to even anchors. -/
theorem primorial_one_eq_one : CausalCut.primorial 1 = 1 := by decide

theorem primorial_one_divides_all (n : Nat) :
    CausalCut.primorial 1 ∣ n := by
  simp [primorial_one_eq_one]

#print axioms primorial_one_eq_one
#print axioms primorial_one_divides_all

/-- Uniform-in-ALL-n arithmetic deadline supply.
The cutoff Y can vary with n and may be as small as 1, for which
the primorial P(1)=1 divides every n. This is deliberately a
new unproved quantitative predicate, not a restatement of Diverges. -/
def FullInputDeadlineSupplyDiverges : Prop :=
  ∀ C : Rat, ∃ N : Nat, ∀ n ≥ N,
    ∃ Y Q R K : Nat, ∃ claims : List (Nat × Nat),
      1 ≤ Y ∧ CausalCut.primorial Y ∣ n ∧
      0 < Q ∧ 0 < R ∧ 0 < K ∧ n < Q^(R+1) ∧
      claims.Pairwise (fun x y => Nat.Coprime x.1 y.1) ∧
      (∀ x ∈ claims,
        CertifiedDeadline n Q x ∧
        ¬ x.1 ∣ n-1 ∧ x.2*x.2 < n) ∧
      C * (((R*K : Nat) : Rat)) <
        (((claims.map (fun x => K / x.2)).sum : Nat) : Rat)

/-- Correct-direction ALL-INPUT reduction, ending at exactly the
CausalCut.Diverges target (not merely the primorial subsequence).
No time/averaging parameter is altered in the proof. -/
theorem full_deadline_supply_implies_divergence
    (h : FullInputDeadlineSupplyDiverges) :
    CausalCut.Diverges := by
  intro C
  obtain ⟨N,hN⟩ := h C
  refine ⟨N, ?_⟩
  intro n hn
  obtain ⟨Y,Q,R,K,claims,hY,hmultiple,hQ,hR,hK,hheight,
      hpair,hcert,hmass⟩ := hN n hn
  have hcharge := multiple_rational_middle_charge
    n Y Q R K claims hmultiple hQ hheight hpair hcert
  have hfilter : CausalCut.weight (CausalCut.Middle n Y) ≤
      CausalCut.weight (CausalCut.Anchored n) := by
    exact CausalCut.rational_weight_filter_le
      (CausalCut.Anchored n) (fun a => Y < a && a*a < n)
  have hf : (0 : Rat) < ((R*K : Nat) : Rat) :=
    Rat.natCast_pos.mpr (Nat.mul_pos hR hK)
  have hupper :
      (((claims.map (fun x => K / x.2)).sum : Nat) : Rat) ≤
      ((R*K : Nat) : Rat) * CausalCut.weight (CausalCut.Anchored n) :=
    Rat.le_trans hcharge
      (Rat.mul_le_mul_of_nonneg_left hfilter (Rat.le_of_lt hf))
  have hlt :
      C * (((R*K : Nat) : Rat)) <
      ((R*K : Nat) : Rat) * CausalCut.weight (CausalCut.Anchored n) := by
    apply (Rat.not_le).mp
    intro hbad
    exact (Rat.not_le.mpr hmass) (Rat.le_trans hupper hbad)
  have hlt' :
      C * (((R*K : Nat) : Rat)) <
      CausalCut.weight (CausalCut.Anchored n) * ((R*K : Nat) : Rat) := by
    simpa only [Rat.mul_comm] using hlt
  exact (Rat.mul_lt_mul_right hf).mp hlt'

#print axioms full_deadline_supply_implies_divergence

#print axioms multiple_rational_middle_charge
#print axioms primorial_rational_middle_charge
#print axioms deadline_supply_implies_middle_divergence

end PrimeCapacity
