import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic

/-! Exact capacitated Hall in integer units. Rows may split between
owners. This is not indivisible row rounding. Cuts retain ALL neighbors. -/
namespace Erdos460.WeightedHall
open Finset

universe u v
variable {α : Type u} {β : Type v} [Fintype α] [Fintype β]

abbrev Units (w : α → Nat) := (a : α) × Fin (w a)

noncomputable def units (w : α → Nat) (s : Finset α) : Finset (Units w) := by
  classical
  exact s.sigma (fun a => (univ : Finset (Fin (w a))))

@[simp] theorem mem_units (w : α → Nat) (s : Finset α) (x : Units w) :
    x ∈ units w s ↔ x.1 ∈ s := by
  classical
  simp [units]

@[simp] theorem card_units (w : α → Nat) (s : Finset α) :
    (units w s).card = ∑ a ∈ s, w a := by
  classical
  simp [units]

noncomputable def forced (E : α → β → Prop) (U : Finset β) : Finset α := by
  classical
  exact univ.filter (fun a => ∀ b, E a b → b ∈ U)

@[simp] theorem mem_forced (E : α → β → Prop) (U : Finset β) (a : α) :
    a ∈ forced E U ↔ ∀ b, E a b → b ∈ U := by
  classical
  simp [forced]

def Cuts (E : α → β → Prop) (w : α → Nat) (c : β → Nat) (e : Nat) : Prop :=
  ∀ U : Finset β, (∑ a ∈ forced E U, w a) ≤ (∑ b ∈ U, c b) + e

def Split (E : α → β → Prop) (w : α → Nat) (c : β → Nat) : Prop :=
  ∃ f : Units w → Units c, Function.Injective f ∧ ∀ x, E x.1 (f x).1

theorem cuts_of_split {E : α → β → Prop} {w : α → Nat} {c : β → Nat}
    (h : Split E w c) : Cuts E w c 0 := by
  classical
  obtain ⟨f,hf,he⟩ := h
  intro U
  have hs : (units w (forced E U)).image f ⊆ units c U := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact (mem_units c U (f x)).mpr
      ((mem_forced E U x.1).mp ((mem_units w _ x).mp hx) (f x).1 (he x))
  have hc := card_le_card hs
  simpa [card_image_of_injective _ hf] using hc

/-- Clone row masses and owner capacities, then use ordinary Hall. -/
theorem split_of_cuts {E : α → β → Prop} {w : α → Nat} {c : β → Nat}
    (h : Cuts E w c 0) : Split E w c := by
  classical
  let t (x : Units w) := units c (univ.filter (E x.1))
  have hh : ∀ s : Finset (Units w), s.card ≤ (s.biUnion t).card := by
    intro s
    let A : Finset α := s.image Sigma.fst
    let U : Finset β := univ.filter (fun b => ∃ a ∈ A, E a b)
    have hs : s ⊆ units w (forced E U) := by
      intro x hx
      apply (mem_units _ _ _).mpr
      apply (mem_forced _ _ _).mpr
      intro b hb
      exact mem_filter.mpr ⟨mem_univ _, x.1, mem_image.mpr ⟨x,hx,rfl⟩,hb⟩
    have hu : s.biUnion t = units c U := by
      ext y
      simp only [mem_biUnion, t, mem_units, mem_filter, mem_univ, true_and,
        U, A, mem_image]
      constructor
      · rintro ⟨x,hx,he⟩
        exact ⟨x.1,⟨x,hx,rfl⟩,he⟩
      · rintro ⟨a,⟨x,hx,rfl⟩,he⟩
        exact ⟨x,hx,he⟩
    calc
      s.card ≤ (units w (forced E U)).card := card_le_card hs
      _ ≤ (units c U).card := by simpa using h U
      _ = (s.biUnion t).card := congrArg Finset.card hu.symm
  obtain ⟨f,hf,he⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hh
  refine ⟨f,hf,?_⟩
  intro x
  exact (mem_filter.mp ((mem_units _ _ _).mp (he x))).2

theorem split_iff_cuts (E : α → β → Prop) (w : α → Nat) (c : β → Nat) :
    Split E w c ↔ Cuts E w c 0 := ⟨cuts_of_split,split_of_cuts⟩

def overflowEdge (E : α → β → Prop) (a : α) : Option β → Prop
  | none => True
  | some b => E a b

def overflowCap (c : β → Nat) (e : Nat) : Option β → Nat
  | none => e
  | some b => c b

def WithOverflow (E : α → β → Prop) (w : α → Nat) (c : β → Nat) (e : Nat) :=
  Split (overflowEdge E) w (overflowCap c e)

private theorem augmented_forced [DecidableEq β] (E : α → β → Prop) (U : Finset β) :
    forced (overflowEdge E) (insert none (U.image some)) = forced E U := by
  classical
  ext a
  simp only [mem_forced]
  constructor
  · intro h b hb
    have hh := h (some b) hb
    simpa using hh
  · intro h b hb
    cases b with
    | none => simp
    | some b => simpa using h b hb

private theorem augmented_capacity [DecidableEq β] (c : β → Nat) (e : Nat) (U : Finset β) :
    (∑ b ∈ insert none (U.image some), overflowCap c e b) = (∑ b ∈ U, c b) + e := by
  classical
  rw [sum_insert (by simp)]
  rw [sum_image]
  · simp [overflowCap, Nat.add_comm]
  · intro a _ b _ h
    exact Option.some.inj h

/-- The overflow sink adds exactly e to each original complete cut. -/
theorem overflow_cuts (E : α → β → Prop) (w : α → Nat) (c : β → Nat) (e : Nat) :
    Cuts (overflowEdge E) w (overflowCap c e) 0 ↔ Cuts E w c e := by
  classical
  constructor
  · intro h U
    simpa only [augmented_forced, augmented_capacity, Nat.add_zero] using
      h (insert none (U.image some))
  · intro h V
    by_cases hn : none ∈ V
    · let U : Finset β := univ.filter (fun b => some b ∈ V)
      have hv : V = insert none (U.image some) := by
        ext b
        cases b with
        | none => simp [hn]
        | some b => simp [U]
      rw [hv, augmented_forced, augmented_capacity, Nat.add_zero]
      exact h U
    · have hf : forced (overflowEdge E) V = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro a ha
        exact hn ((mem_forced _ _ _).mp ha none trivial)
      simp [hf]

theorem overflow_iff_cuts (E : α → β → Prop) (w : α → Nat) (c : β → Nat) (e : Nat) :
    WithOverflow E w c e ↔ Cuts E w c e :=
  (split_iff_cuts (overflowEdge E) w (overflowCap c e)).trans (overflow_cuts E w c e)

noncomputable def deficit (E : α → β → Prop) (w : α → Nat) (c : β → Nat) : Nat := by
  classical
  exact (univ : Finset (Finset β)).sup
    (fun U => (∑ a ∈ forced E U, w a) - (∑ b ∈ U, c b))

theorem deficit_le_iff (E : α → β → Prop) (w : α → Nat) (c : β → Nat) (e : Nat) :
    deficit E w c ≤ e ↔ Cuts E w c e := by
  classical
  simp only [deficit, sup_le_iff, mem_univ, forall_const, Cuts,
    Nat.sub_le_iff_le_add, Nat.add_comm]

/-- Exact least overflow in common integer units. This includes isolated
rows and zero capacities, and does not assert whole-row rounding. -/
theorem overflow_iff_deficit (E : α → β → Prop) (w : α → Nat) (c : β → Nat) (e : Nat) :
    WithOverflow E w c e ↔ deficit E w c ≤ e :=
  (overflow_iff_cuts E w c e).trans (deficit_le_iff E w c e).symm

theorem exists_at_deficit (E : α → β → Prop) (w : α → Nat) (c : β → Nat) :
    WithOverflow E w c (deficit E w c) :=
  (overflow_iff_deficit E w c _).mpr (Nat.le_refl _)

theorem two_units_split :
    Split (fun _ : Fin 1 => fun _ : Fin 2 => True) (fun _ => 2) (fun _ => 1) := by
  refine ⟨fun x => ⟨x.2,0⟩,?_,fun _ => trivial⟩
  rintro ⟨a,i⟩ ⟨b,j⟩ h
  have hi : i = j := congrArg Sigma.fst h
  have ha : a = b := Subsingleton.elim _ _
  cases ha
  cases hi
  rfl

theorem isolated_unit :
    ¬ Split (fun _ : Fin 1 => fun _ : Fin 1 => False) (fun _ => 1) (fun _ => 1) := by
  rintro ⟨_,_,he⟩
  exact he ⟨0,0⟩

#print axioms cuts_of_split
#print axioms split_of_cuts
#print axioms split_iff_cuts
#print axioms overflow_cuts
#print axioms overflow_iff_cuts
#print axioms deficit_le_iff
#print axioms overflow_iff_deficit
#print axioms exists_at_deficit
#print axioms two_units_split
#print axioms isolated_unit
end Erdos460.WeightedHall
