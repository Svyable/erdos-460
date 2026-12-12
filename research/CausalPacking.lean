import Lean

/-! Causal packing relaxation for the strict anchored greedy prefix.
Exact rational weights; no analytic or prime distribution hypotheses. -/
namespace Erdos460.CausalPacking

/-- Sum over the positions below a cutoff. -/
def prefixSum (D : Nat) (f : Nat → Rat) : Rat :=
  ((List.range D).map f).sum

theorem prefixSum_zero (D : Nat) (f : Nat → Rat)
    (h : ∀ d, d < D → f d = 0) : prefixSum D f = 0 := by
  unfold prefixSum
  have he : ∀ l : List Nat, (∀ d ∈ l, f d = 0) → (l.map f).sum = 0 := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons a l ih =>
      intro hz
      have ha := hz a (by simp)
      have ht := ih (fun d hd => hz d (by simp [hd]))
      simp only [List.map_cons, List.sum_cons, ha, ht]
      grind
  exact he _ (fun d hd => h d (List.mem_range.mp hd))

theorem prefixSum_mono (D : Nat) (f g : Nat → Rat)
    (h : ∀ d, d < D → f d ≤ g d) : prefixSum D f ≤ prefixSum D g := by
  unfold prefixSum
  have he : ∀ l : List Nat, (∀ d ∈ l, f d ≤ g d) →
      (l.map f).sum ≤ (l.map g).sum := by
    intro l
    induction l with
    | nil => intro _; change (0 : Rat) ≤ 0; decide
    | cons a l ih =>
      intro hz
      have ha := hz a (by simp)
      have ht := ih (fun d hd => hz d (by simp [hd]))
      simp only [List.map_cons, List.sum_cons]
      grind
  exact he _ (fun d hd => h d (List.mem_range.mp hd))

/-- A causal conflict graph, with only eligible vertices selected.
The edge is used from an earlier vertex to a later vertex. -/
def Greedy (D : Nat) (eligible : Nat → Bool) (edge : Nat → Nat → Bool)
    (selected : Nat → Bool) : Prop :=
  ∀ d, d < D →
    (selected d = true ↔ eligible d = true ∧
      ∀ a, a < d → selected a = true → edge a d = false)

def incoming (edge : Nat → Nat → Bool) (x : Nat → Rat) (d : Nat) : Rat :=
  prefixSum d fun a => if edge a d then x a else 0

/-- Pair packing is weaker than all prime-clique packing constraints.
The cover constraint is causal: only earlier neighbors count. -/
def Feasible (D : Nat) (eligible : Nat → Bool) (edge : Nat → Nat → Bool)
    (x : Nat → Rat) : Prop :=
  (∀ d, d < D → 0 ≤ x d) ∧
  (∀ d, d < D → eligible d = false → x d = 0) ∧
  (∀ d, d < D → eligible d = true → 1 ≤ x d + incoming edge x d) ∧
  (∀ a d, a < d → d < D → edge a d = true → x a + x d ≤ 1)

/-- Exactness from first principles, even with only pair packing.
No objective, arithmetic factorization, or integrality assumption. -/
theorem causal_rigidity {D : Nat} {eligible selected : Nat → Bool}
    {edge : Nat → Nat → Bool} {x : Nat → Rat}
    (hg : Greedy D eligible edge selected)
    (hf : Feasible D eligible edge x) :
    ∀ d, d < D → (selected d = true → 1 ≤ x d) ∧
      (selected d = false → x d = 0) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro hd
    constructor
    · intro hs
      obtain ⟨he, hno⟩ := (hg d hd).mp hs
      have hzero : incoming edge x d = 0 := by
        apply prefixSum_zero
        intro a ha
        cases hea : edge a d with
        | false => simp
        | true =>
          have hsa : selected a = false := by
            cases hsa : selected a with
            | false => rfl
            | true => have hh := hno a ha hsa; simp [hea] at hh
          simp [(ih a ha (by omega)).2 hsa]
      have hc := hf.2.2.1 d hd he
      rw [hzero] at hc
      grind
    · intro hs
      cases he : eligible d with
      | false => exact hf.2.1 d hd he
      | true =>
        classical
        have hex : ∃ a, a < d ∧ selected a = true ∧ edge a d = true := by
          apply Classical.byContradiction
          intro hn
          have hno : ∀ a, a < d → selected a = true → edge a d = false := by
            intro a ha hsa
            cases h : edge a d with
            | false => rfl
            | true => exact False.elim (hn ⟨a,ha,hsa,h⟩)
          have ht := (hg d hd).mpr ⟨he,hno⟩
          simp [hs] at ht
        obtain ⟨a, ha, hsa, hea⟩ := hex
        have h1 := (ih a ha (by omega)).1 hsa
        have hp := hf.2.2.2 a d ha hd hea
        have hx := hf.1 d hd
        grind

/-- A coordinatewise minimum feasible vector, hence an exact optimum
for every nonnegative rational objective. -/
def indicator (selected : Nat → Bool) (d : Nat) : Rat :=
  if selected d then 1 else 0

theorem optimum_lower {D : Nat} {eligible selected : Nat → Bool}
    {edge : Nat → Nat → Bool} {x c : Nat → Rat}
    (hg : Greedy D eligible edge selected)
    (hf : Feasible D eligible edge x)
    (hc : ∀ d, d < D → 0 ≤ c d) :
    prefixSum D (fun d => c d * indicator selected d) ≤
      prefixSum D (fun d => c d * x d) := by
  apply prefixSum_mono
  intro d hd
  have h := causal_rigidity hg hf d hd
  have hle : indicator selected d ≤ x d := by
    cases hs : selected d with
    | false => simp [indicator, hs, h.2 hs]
    | true => simpa [indicator, hs] using h.1 hs
  exact Rat.mul_le_mul_of_nonneg_left hle (hc d hd)

#print axioms causal_rigidity
#print axioms optimum_lower

theorem prefixSum_single_le (D : Nat) (f : Nat → Rat) (a : Nat)
    (ha : a < D) (hf : ∀ d, d < D → 0 ≤ f d) :
    f a ≤ prefixSum D f := by
  unfold prefixSum
  have hnn : ∀ l : List Nat, (∀ d ∈ l, 0 ≤ f d) → 0 ≤ (l.map f).sum := by
    intro l
    induction l with
    | nil => intro _; change (0 : Rat) ≤ 0; decide
    | cons c l ih =>
      intro hn
      have hc := hn c (by simp)
      have ht := ih (fun d hd => hn d (by simp [hd]))
      simp only [List.map_cons, List.sum_cons]
      grind
  have he : ∀ l : List Nat, (∀ d ∈ l, 0 ≤ f d) → a ∈ l →
      f a ≤ (l.map f).sum := by
    intro l
    induction l with
    | nil => simp
    | cons b l ih =>
      intro hn hm
      have hb := hn b (by simp)
      have hl : ∀ d ∈ l, 0 ≤ f d := fun d hd => hn d (by simp [hd])
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hm with rfl | ht
      · have hsum := hnn l hl
        grind
      · have hh := ih hl ht
        grind
  exact he _ (fun d hd => hf d (List.mem_range.mp hd)) (List.mem_range.mpr ha)

theorem rejected_has_predecessor {D d : Nat} {eligible selected : Nat → Bool}
    {edge : Nat → Nat → Bool} (hg : Greedy D eligible edge selected)
    (hd : d < D) (he : eligible d = true) (hs : selected d = false) :
    ∃ a, a < d ∧ selected a = true ∧ edge a d = true := by
  apply Classical.byContradiction
  intro hn
  have hno : ∀ a, a < d → selected a = true → edge a d = false := by
    intro a ha hsa
    cases h : edge a d with
    | false => rfl
    | true => exact False.elim (hn ⟨a,ha,hsa,h⟩)
  have ht := (hg d hd).mpr ⟨he,hno⟩
  simp [hs] at ht

theorem indicator_feasible {D : Nat} {eligible selected : Nat → Bool}
    {edge : Nat → Nat → Bool} (hg : Greedy D eligible edge selected) :
    Feasible D eligible edge (indicator selected) := by
  have hnonneg : ∀ a, 0 ≤ indicator selected a := by
    intro a
    cases h : selected a <;> simp [indicator, h] <;> grind
  refine ⟨fun d _ => hnonneg d, ?_, ?_, ?_⟩
  · intro d hd he
    cases hs : selected d with
    | false => simp [indicator, hs]
    | true =>
      have ht := ((hg d hd).mp hs).1
      simp [he] at ht
  · intro d hd he
    have hi : ∀ a, a < d → 0 ≤ (if edge a d then indicator selected a else 0) := by
      intro a _
      cases h : edge a d <;> simp [hnonneg a]
    have hin : 0 ≤ incoming edge (indicator selected) d := by
      have hh := prefixSum_mono d (fun _ => 0)
        (fun a => if edge a d then indicator selected a else 0) hi
      rw [prefixSum_zero d (fun _ => 0) (by simp)] at hh
      exact hh
    cases hs : selected d with
    | true =>
      simp only [indicator, hs, ite_true]
      grind
    | false =>
      obtain ⟨a, ha, hsa, hea⟩ := rejected_has_predecessor hg hd he hs
      have hsingle := prefixSum_single_le d
        (fun b => if edge b d then indicator selected b else 0) a ha hi
      simp [hea, indicator, hsa] at hsingle
      change (1 : Rat) ≤ incoming edge (indicator selected) d at hsingle
      simp only [indicator, hs, Bool.false_eq_true, ite_false]
      grind
  · intro a d ha hd he
    cases hsa : selected a <;> cases hsd : selected d
    · simp [indicator, hsa, hsd]; grind
    · simp [indicator, hsa, hsd]; grind
    · simp [indicator, hsa, hsd]; grind
    · have hn := ((hg d hd).mp hsd).2 a ha hsa
      simp [he] at hn

/-- The strict anchored problem itself, in positive-offset coordinates.
Index zero is excluded; all offsets are strictly below the anchor. -/
def anchorEligible (n d : Nat) : Bool :=
  decide (0 < d ∧ d < n ∧ Nat.Coprime (n-d) n)

def offsetConflict (n a d : Nat) : Bool :=
  decide (¬ Nat.Coprime (n-a) (n-d))

def AnchoredPrefix (n D : Nat) (selected : Nat → Bool) : Prop :=
  ∀ d, d < D → (selected d = true ↔
    (0 < d ∧ d < n ∧ Nat.Coprime (n-d) n) ∧
    ∀ a, a < d → selected a = true → Nat.Coprime (n-a) (n-d))

theorem anchor_graph {n D : Nat} {selected : Nat → Bool}
    (h : AnchoredPrefix n D selected) :
    Greedy D (anchorEligible n) (offsetConflict n) selected := by
  intro d hd
  simpa [anchorEligible, offsetConflict] using h d hd

def reciprocalCost (a : Nat) : Rat := 1 / (a : Rat)

theorem reciprocalCost_nonneg (a : Nat) : 0 ≤ reciprocalCost a := by
  simp only [reciprocalCost, Rat.div_def, Rat.one_mul]
  by_cases h : a = 0
  · subst a; grind
  · have hp : 0 < (a : Rat) := Rat.natCast_pos.mpr (by omega)
    have hi := Rat.inv_pos.mpr hp
    grind

/-- Exact rational optimum for the strict anchored prefix: the actual
greedy vector is feasible, and its harmonic weight is no larger than
that of ANY feasible fractional vector satisfying pair packing. -/
theorem anchored_harmonic_optimum {n D : Nat} {selected : Nat → Bool}
    (h : AnchoredPrefix n D selected) :
    Feasible D (anchorEligible n) (offsetConflict n) (indicator selected) ∧
    ∀ x, Feasible D (anchorEligible n) (offsetConflict n) x →
      prefixSum D (fun d => reciprocalCost d * indicator selected d) ≤
        prefixSum D (fun d => reciprocalCost d * x d) := by
  exact ⟨indicator_feasible (anchor_graph h), fun x hx =>
    optimum_lower (anchor_graph h) hx (fun d _ => reciprocalCost_nonneg d)⟩

#print axioms indicator_feasible
#print axioms anchor_graph
#print axioms anchored_harmonic_optimum

/-- A quantitative relaxation. Each cover and edge constraint may have
its own slack, rather than an assumed uniform perturbation. -/
def ApproxFeasible (D : Nat) (eligible : Nat → Bool) (edge : Nat → Nat → Bool)
    (x coverSlack : Nat → Rat) (packSlack : Nat → Nat → Rat) : Prop :=
  (∀ d, d < D → 0 ≤ x d) ∧
  (∀ d, d < D → eligible d = false → x d = 0) ∧
  (∀ d, d < D → eligible d = true →
    1 ≤ x d + incoming edge x d + coverSlack d) ∧
  (∀ a d, a < d → d < D → edge a d = true →
    x a + x d ≤ 1 + packSlack a d)

/-- A local envelope for how feasibility defects propagate through the
causal graph. At a rejected eligible vertex, only ONE chosen actual
predecessor is needed. At a selected vertex, all incoming edges count. -/
def ErrorBudget (D : Nat) (eligible selected : Nat → Bool)
    (edge : Nat → Nat → Bool) (err coverSlack : Nat → Rat)
    (packSlack : Nat → Nat → Rat) : Prop :=
  (∀ d, d < D → 0 ≤ err d) ∧
  (∀ d, d < D → selected d = true →
    incoming edge err d + coverSlack d ≤ err d) ∧
  (∀ d, d < D → eligible d = true → selected d = false →
    ∃ a, a < d ∧ selected a = true ∧ edge a d = true ∧
      err a + packSlack a d ≤ err d)

/-- Robust causal rigidity: approximate covers and pair packings can be
certified by a forward error envelope. No cancellation of signed error
or independence between different owner columns is assumed. -/
theorem robust_rigidity {D : Nat} {eligible selected : Nat → Bool}
    {edge : Nat → Nat → Bool} {x err coverSlack : Nat → Rat}
    {packSlack : Nat → Nat → Rat}
    (hg : Greedy D eligible edge selected)
    (hf : ApproxFeasible D eligible edge x coverSlack packSlack)
    (hb : ErrorBudget D eligible selected edge err coverSlack packSlack) :
    ∀ d, d < D → (selected d = true → 1 - err d ≤ x d) ∧
      (selected d = false → x d ≤ err d) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro hd
    constructor
    · intro hs
      obtain ⟨he,hno⟩ := (hg d hd).mp hs
      have hin : incoming edge x d ≤ incoming edge err d := by
        apply prefixSum_mono
        intro a ha
        cases hea : edge a d with
        | false => simp
        | true =>
          have hsa : selected a = false := by
            cases hsa : selected a with
            | false => rfl
            | true => have hh := hno a ha hsa; simp [hea] at hh
          simp only [ite_true]
          exact (ih a ha (by omega)).2 hsa
      have hc := hf.2.2.1 d hd he
      have he' := hb.2.1 d hd hs
      grind
    · intro hs
      cases he : eligible d with
      | false =>
        have hz := hf.2.1 d hd he
        have he' := hb.1 d hd
        grind
      | true =>
        obtain ⟨a,ha,hsa,hea,he'⟩ := hb.2.2 d hd he hs
        have hlow := (ih a ha (by omega)).1 hsa
        have hp := hf.2.2.2 a d ha hd hea
        grind

/-- The weighted error budget transfers to the actual greedy cost.
In the exact case the envelope is zero; this also permits certified
nonzero error at a sparse set of constraints. -/
theorem robust_cost_lower {D : Nat} {eligible selected : Nat → Bool}
    {edge : Nat → Nat → Bool} {x c err coverSlack : Nat → Rat}
    {packSlack : Nat → Nat → Rat}
    (hg : Greedy D eligible edge selected)
    (hf : ApproxFeasible D eligible edge x coverSlack packSlack)
    (hb : ErrorBudget D eligible selected edge err coverSlack packSlack)
    (hc : ∀ d, d < D → 0 ≤ c d) :
    prefixSum D (fun d => c d * (indicator selected d - err d)) ≤
      prefixSum D (fun d => c d * x d) := by
  apply prefixSum_mono
  intro d hd
  have h := robust_rigidity hg hf hb d hd
  have hle : indicator selected d - err d ≤ x d := by
    cases hs : selected d with
    | false =>
      have hx := hf.1 d hd
      have he := hb.1 d hd
      simp [indicator, hs]
      grind
    | true => simpa [indicator, hs] using h.1 hs
  exact Rat.mul_le_mul_of_nonneg_left hle (hc d hd)

#print axioms robust_rigidity
#print axioms robust_cost_lower

end Erdos460.CausalPacking
