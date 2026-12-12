import research.CausalPacking

/-! Finite dual certificates for the exact causal packing problem.
Every derivation uses only original constraints, addition and
nonnegative scaling. No LP strong-duality assumption is used. -/
namespace Erdos460.CausalPacking

abbrev Form := (Nat → Rat) → Rat

inductive Certificate (D : Nat) (eligible : Nat → Bool)
    (edge : Nat → Nat → Bool) : Form → Rat → Prop where
  | zero : Certificate D eligible edge (fun _ => 0) 0
  | nonneg (d : Nat) (hd : d < D) :
      Certificate D eligible edge (fun x => x d) 0
  | ineligible (d : Nat) (hd : d < D) (he : eligible d = false) :
      Certificate D eligible edge (fun x => -x d) 0
  | cover (d : Nat) (hd : d < D) (he : eligible d = true) :
      Certificate D eligible edge (fun x => x d + incoming edge x d) 1
  | packing (a d : Nat) (ha : a < d) (hd : d < D) (he : edge a d = true) :
      Certificate D eligible edge (fun x => -x a - x d) (-1)
  | add {f g : Form} {r s : Rat}
      (hf : Certificate D eligible edge f r)
      (hg : Certificate D eligible edge g s) :
      Certificate D eligible edge (fun x => f x + g x) (r+s)
  | scale {f : Form} {r k : Rat} (hk : 0 ≤ k)
      (hf : Certificate D eligible edge f r) :
      Certificate D eligible edge (fun x => k*f x) (k*r)

theorem Certificate.sound {D : Nat} {eligible : Nat → Bool}
    {edge : Nat → Nat → Bool} {f : Form} {r : Rat}
    (h : Certificate D eligible edge f r) {x : Nat → Rat}
    (hx : Feasible D eligible edge x) : r ≤ f x := by
  induction h with
  | zero => change (0 : Rat) ≤ 0; decide
  | nonneg d hd => exact hx.1 d hd
  | ineligible d hd he =>
    have h := hx.2.1 d hd he
    grind
  | cover d hd he => exact hx.2.2.1 d hd he
  | packing a d ha hd he =>
    have h := hx.2.2.2 a d ha hd he
    grind
  | add hf hg ihf ihg => grind
  | scale hk hf ih => exact Rat.mul_le_mul_of_nonneg_left ih hk

/-- Sum local derivations without changing the allowed proof operations. -/
theorem sum_certificate {D : Nat} {eligible : Nat → Bool}
    {edge : Nat → Nat → Bool} (l : List Nat) (f : Nat → Form) (r : Nat → Rat)
    (h : ∀ a ∈ l, Certificate D eligible edge (f a) (r a)) :
    Certificate D eligible edge (fun x => (l.map fun a => f a x).sum)
      (l.map r).sum := by
  induction l with
  | nil => exact Certificate.zero
  | cons a l ih =>
    exact Certificate.add (h a (by simp)) (ih (fun b hb => h b (by simp [hb])))

theorem negative_incoming_certificate {D d : Nat} {eligible : Nat → Bool}
    {edge : Nat → Nat → Bool}
    (h : ∀ a, a < d → edge a d = true →
      Certificate D eligible edge (fun x => -x a) 0) :
    Certificate D eligible edge (fun x => -incoming edge x d) 0 := by
  have hc := sum_certificate (D := D) (eligible := eligible) (edge := edge)
    (List.range d) (fun a x => -(if edge a d then x a else 0)) (fun _ => 0)
    (by
      intro a ha
      cases he : edge a d with
      | false =>
        simpa using (Certificate.zero :
          Certificate D eligible edge (fun _ => 0) 0)
      | true =>
        simpa [he] using h a (List.mem_range.mp ha) he)
  have hz : ((List.range d).map fun _ : Nat => (0 : Rat)).sum = 0 :=
    prefixSum_zero d (fun _ => 0) (by simp)
  rw [hz] at hc
  have he : (fun x : Nat → Rat =>
      ((List.range d).map fun a => -(if edge a d then x a else 0)).sum) =
      (fun x => -incoming edge x d) := by
    funext x
    unfold incoming prefixSum
    generalize List.range d = l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons]
      grind
  rw [he] at hc
  exact hc

/-- Forward elimination produces an actual conic derivation of every
coordinate inequality, not just a semantic consequence. -/
theorem coordinate_certificate {D : Nat} {eligible selected : Nat → Bool}
    {edge : Nat → Nat → Bool} (hg : Greedy D eligible edge selected) :
    ∀ d, d < D →
      (selected d = true → Certificate D eligible edge (fun x => x d) 1) ∧
      (selected d = false → Certificate D eligible edge (fun x => -x d) 0) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro hd
    constructor
    · intro hs
      obtain ⟨he,hno⟩ := (hg d hd).mp hs
      have hn := negative_incoming_certificate (D := D) (eligible := eligible)
        (edge := edge) (d := d) (by
          intro a ha hea
          have hsa : selected a = false := by
            cases hs' : selected a with
            | false => rfl
            | true => have hh := hno a ha hs'; simp [hea] at hh
          exact (ih a ha (by omega)).2 hsa)
      have hc := Certificate.add (Certificate.cover d hd he) hn
      have heq : (fun x : Nat → Rat => x d + incoming edge x d +
          -incoming edge x d) = (fun x => x d) := by funext x; grind
      rw [heq] at hc
      have h1 : (1 : Rat) + 0 = 1 := by grind
      rwa [h1] at hc
    · intro hs
      cases he : eligible d with
      | false => exact Certificate.ineligible d hd he
      | true =>
        obtain ⟨a,ha,hsa,hea⟩ := rejected_has_predecessor hg hd he hs
        have hc := Certificate.add (Certificate.packing a d ha hd hea)
          ((ih a ha (by omega)).1 hsa)
        have heq : (fun x : Nat → Rat => -x a - x d + x a) =
            (fun x => -x d) := by funext x; grind
        rw [heq] at hc
        have hz : (-1 : Rat) + 1 = 0 := by grind
        rwa [hz] at hc

/-- The exact greedy harmonic objective admits a finite derivation from
the pair-packing LP constraints using only nonnegative multipliers. -/
theorem exact_objective_certificate {D : Nat} {eligible selected : Nat → Bool}
    {edge : Nat → Nat → Bool} (hg : Greedy D eligible edge selected)
    (c : Nat → Rat) (hc : ∀ d, d < D → 0 ≤ c d) :
    Certificate D eligible edge (fun x => prefixSum D (fun d => c d * x d))
      (prefixSum D (fun d => c d * indicator selected d)) := by
  apply sum_certificate
  intro d hd
  have hd' := List.mem_range.mp hd
  cases hs : selected d with
  | true =>
    have h := Certificate.scale (hc d hd') ((coordinate_certificate hg d hd').1 hs)
    simpa [indicator, hs] using h
  | false =>
    have h := Certificate.scale (hc d hd') (Certificate.nonneg d hd' :
      Certificate D eligible edge (fun x => x d) 0)
    simpa [indicator, hs] using h

theorem anchored_exact_dual {n D : Nat} {selected : Nat → Bool}
    (h : AnchoredPrefix n D selected) :
    Certificate D (anchorEligible n) (offsetConflict n)
      (fun x => prefixSum D (fun d => reciprocalCost d * x d))
      (prefixSum D (fun d => reciprocalCost d * indicator selected d)) :=
  exact_objective_certificate (anchor_graph h) reciprocalCost (fun d _ => reciprocalCost_nonneg d)

#print axioms Certificate.sound
#print axioms sum_certificate
#print axioms negative_incoming_certificate
#print axioms coordinate_certificate
#print axioms exact_objective_certificate
#print axioms anchored_exact_dual
end Erdos460.CausalPacking
