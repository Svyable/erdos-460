import Lean

namespace Erdos460.MandatoryPrimeKernel

/-- A selected set of paid witness primes hits every nonfree clause. -/
def Covers (cs : List (List Nat)) (S : Nat → Prop) : Prop :=
  ∀ c ∈ cs, ∃ p ∈ c, S p

def Mandatory (cs : List (List Nat)) (p : Nat) : Prop :=
  [p] ∈ cs

/-- Singleton clauses force their prime in every feasible cover. -/
theorem mandatory_subset (cs : List (List Nat)) (S : Nat → Prop)
    (h : Covers cs S) : ∀ p, Mandatory cs p → S p := by
  intro p hp
  obtain ⟨q,hq,hs⟩ := h [p] hp
  have he : q = p := by simpa using hq
  simpa [he] using hs

/-- A cover is equivalent to an actual choice of one paid prime per clause.
Identical clauses may use the same witness without loss. -/
theorem cover_iff_assignment (cs : List (List Nat)) (S : Nat → Prop) :
    Covers cs S ↔ ∃ f : List Nat → Nat, ∀ c ∈ cs, f c ∈ c ∧ S (f c) := by
  classical
  constructor
  · intro h
    let f : List Nat → Nat := fun c =>
      if hc : c ∈ cs then Classical.choose (h c hc) else 0
    refine ⟨f, ?_⟩
    intro c hc
    simpa [f,hc] using Classical.choose_spec (h c hc)
  · rintro ⟨f,h⟩ c hc
    exact ⟨f c,(h c hc).1,(h c hc).2⟩

/-- Completing the singleton kernel only needs to hit its residual clauses. -/
theorem residual_completion (cs : List (List Nat)) (E : Nat → Prop)
    (h : ∀ c ∈ cs, (¬ ∃ p ∈ c, Mandatory cs p) → ∃ p ∈ c, E p) :
    Covers cs (fun p => Mandatory cs p ∨ E p) := by
  intro c hc
  classical
  by_cases hx : ∃ p ∈ c, Mandatory cs p
  · obtain ⟨p,hp,hm⟩ := hx
    exact ⟨p,hp,Or.inl hm⟩
  · obtain ⟨p,hp,he⟩ := h c hc hx
    exact ⟨p,hp,Or.inr he⟩

/-- When the singleton kernel covers all clauses, it minimizes every
monotone cost, including the owner-excess objective. -/
theorem kernel_optimal {α : Type} (cs : List (List Nat))
    (cost : (Nat → Prop) → α) (le : α → α → Prop)
    (mono : ∀ S T, (∀ p, S p → T p) → le (cost S) (cost T))
    (h : Covers cs (Mandatory cs)) (S : Nat → Prop) (hs : Covers cs S) :
    Covers cs (Mandatory cs) ∧ le (cost (Mandatory cs)) (cost S) :=
  ⟨h, mono _ _ (mandatory_subset cs S hs)⟩

/-- Integer-scaled positive-part excess is monotone and 1-Lipschitz
under adding nonnegative prime mass. -/
theorem excess_increment (h k b : Nat) :
    h-b ≤ h+k-b ∧ h+k-b ≤ h-b+k := by omega

theorem summed_excess_increment (xs : List (Nat × Nat × Nat)) :
    (xs.map (fun x => x.1-x.2.2)).sum ≤
      (xs.map (fun x => x.1+x.2.1-x.2.2)).sum ∧
    (xs.map (fun x => x.1+x.2.1-x.2.2)).sum ≤
      (xs.map (fun x => x.1-x.2.2)).sum + (xs.map (fun x => x.2.1)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h := excess_increment x.1 x.2.1 x.2.2
    simp only [List.map_cons, List.sum_cons]
    omega

/-- A deadline witness with only one possible blocking prime forces that
prime to be acquired no later than the witness. A second private hit
must therefore be rejected by that same prime. The supplied owner rule
is the exact acceptance-or-earlier-blocker dichotomy. -/
theorem two_private_hits (p d₁ d₂ a : Nat)
    (hlt : d₁ < d₂)
    (h₁ : a = d₁ ∨ ∃ q, q = p ∧ a < d₁) :
    a < d₂ ∧ ¬ a = d₂ := by
  have ha : a ≤ d₁ := by
    rcases h₁ with h | ⟨_,_,h⟩ <;> omega
  omega

/-- A potential-blocker singleton yields an acquisition deadline
without knowing which earlier eligible offsets were actually accepted.
The hypotheses are the local greedy acceptance and rejection rules. -/
theorem private_deadline (p d : Nat) (owner : Nat → Nat)
    (accepted : Prop) (possible : Nat → Prop)
    (haccept : accepted → owner p = d)
    (hreject : ¬ accepted → ∃ q, possible q ∧ owner q < d)
    (hunique : ∀ q, possible q → q = p) :
    owner p ≤ d := by
  classical
  by_cases h : accepted
  · have he := haccept h
    omega
  · obtain ⟨q,hq,hd⟩ := hreject h
    have he := hunique q hq
    rw [he] at hd
    omega

/-- An earlier certified deadline plus a later potential-blocker
singleton produces a mandatory actual rejection witness. -/
theorem deadline_forces_singleton (p d₀ d : Nat) (owner : Nat → Nat)
    (accepted : Prop) (possible : Nat → Prop) (witnesses : List Nat)
    (hdeadline : owner p ≤ d₀) (hlt : d₀ < d)
    (haccept : accepted → owner p = d)
    (hcomplete : ¬ accepted → ∃ q ∈ witnesses, possible q)
    (hsound : ∀ q ∈ witnesses, possible q)
    (hunique : ∀ q, possible q → q = p) :
    ¬ accepted ∧ p ∈ witnesses ∧ ∀ q ∈ witnesses, q = p := by
  have hn : ¬ accepted := by
    intro ha
    have he := haccept ha
    omega
  obtain ⟨q,hq,hqp⟩ := hcomplete hn
  have he := hunique q hqp
  refine ⟨hn, ?_, fun r hr => hunique r (hsound r hr)⟩
  simpa [he] using hq

end Erdos460.MandatoryPrimeKernel

#print axioms Erdos460.MandatoryPrimeKernel.mandatory_subset
#print axioms Erdos460.MandatoryPrimeKernel.cover_iff_assignment
#print axioms Erdos460.MandatoryPrimeKernel.residual_completion
#print axioms Erdos460.MandatoryPrimeKernel.kernel_optimal
#print axioms Erdos460.MandatoryPrimeKernel.excess_increment
#print axioms Erdos460.MandatoryPrimeKernel.summed_excess_increment
#print axioms Erdos460.MandatoryPrimeKernel.two_private_hits
#print axioms Erdos460.MandatoryPrimeKernel.private_deadline
#print axioms Erdos460.MandatoryPrimeKernel.deadline_forces_singleton
