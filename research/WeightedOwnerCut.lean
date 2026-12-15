import SeedRetirement

/-! Weighted cuts on the actual chronological owner graph.
All weights are nonnegative integer units, so rational charges can be
cleared by a common denominator. No analytic supply or small-excess
hypothesis is assumed here. A cut must contain EVERY legal owner of
each charged row, not only one conveniently chosen blocker. -/
namespace Erdos460.WeightedOwnerCut
open Erdos460.Acquisition Erdos460.SeedRetirement

universe u v

def total {α : Type u} (f : α → Nat) : List α → Nat
  | [] => 0
  | a :: as => f a + total f as

theorem total_zero {α : Type u} (xs : List α) :
    total (fun _ => 0) xs = 0 := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp [total, ih]

theorem total_add {α : Type u} (f g : α → Nat) (xs : List α) :
    total (fun a => f a + g a) xs = total f xs + total g xs := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp only [total, ih]; omega

theorem total_mono {α : Type u} (f g : α → Nat) (xs : List α)
    (h : ∀ a ∈ xs, f a ≤ g a) : total f xs ≤ total g xs := by
  induction xs with
  | nil => simp [total]
  | cons a as ih =>
    have ha := h a (by simp)
    have hs := ih (fun x hx => h x (by simp [hx]))
    simp only [total]
    omega

theorem total_congr {α : Type u} (f g : α → Nat) (xs : List α)
    (h : ∀ a ∈ xs, f a = g a) : total f xs = total g xs :=
  Nat.le_antisymm
    (total_mono f g xs (fun a ha => Nat.le_of_eq (h a ha)))
    (total_mono g f xs (fun a ha => Nat.le_of_eq (h a ha).symm))

theorem total_filter_le {α : Type u} (f : α → Nat)
    (keep : α → Bool) (xs : List α) :
    total f (xs.filter keep) ≤ total f xs := by
  induction xs with
  | nil => simp [total]
  | cons a as ih =>
    cases hk : keep a <;> simp [hk, total] <;> omega

theorem total_comm {α : Type u} {β : Type v}
    (f : α → β → Nat) (xs : List α) (ys : List β) :
    total (fun a => total (f a) ys) xs =
      total (fun b => total (fun a => f a b) xs) ys := by
  induction xs with
  | nil => simp [total, total_zero]
  | cons a as ih =>
    simpa only [total, total_add] using
      congrArg (fun z => total (f a) ys + z) ih

theorem indicator_ge (b w : Nat) (bs : List Nat) (hb : b ∈ bs) :
    w ≤ total (fun c => if b = c then w else 0) bs := by
  induction bs with
  | nil => simp at hb
  | cons c cs ih =>
    rcases List.mem_cons.mp hb with he | ht
    · subst c
      simp [total]
    · have hh := ih ht
      simp only [total]
      omega

theorem indicator_zero (b w : Nat) (bs : List Nat) (hb : b ∉ bs) :
    total (fun c => if b = c then w else 0) bs = 0 := by
  calc
    total (fun c => if b = c then w else 0) bs =
        total (fun _ => 0) bs := by
      apply total_congr
      intro c hc
      apply ite_eq_right
      intro he
      apply hb
      simpa [he] using hc
    _ = 0 := total_zero bs

theorem indicator_eq (b w : Nat) (bs : List Nat)
    (hn : bs.Nodup) (hb : b ∈ bs) :
    total (fun c => if b = c then w else 0) bs = w := by
  induction bs with
  | nil => simp at hb
  | cons c cs ih =>
    have hnd := List.nodup_cons.mp hn
    by_cases he : b = c
    · subst b
      have hz := indicator_zero c w cs hnd.1
      simp [total, hz]
    · have ht : b ∈ cs := (List.mem_cons.mp hb).resolve_left he
      have hh := ih hnd.2 ht
      simp [total, he, hh]

/-- Full load at an owner, retaining every row and its full weight. -/
def load {α : Type u} (w : α → Nat) (assignment : α → Nat)
    (rows : List α) (b : Nat) : Nat :=
  total (fun r => if assignment r = b then w r else 0) rows

/-- Exact conservation, even when many rows use the same owner. -/
theorem load_conservation {α : Type u} (w : α → Nat)
    (assignment : α → Nat) (rows : List α) (owners : List Nat)
    (hn : owners.Nodup) (h : ∀ r ∈ rows, assignment r ∈ owners) :
    total (load w assignment rows) owners = total w rows := by
  change total (fun b => total (fun r => if assignment r = b then w r else 0) rows) owners = _
  rw [← total_comm]
  apply total_congr
  intro r hr
  exact indicator_eq (assignment r) (w r) owners hn (h r hr)

theorem demand_le_pool_load {α : Type u} (w : α → Nat)
    (assignment : α → Nat) (rows : List α) (pool : List Nat)
    (h : ∀ r ∈ rows, assignment r ∈ pool) :
    total w rows ≤ total (load w assignment rows) pool := by
  calc
    total w rows ≤
        total (fun r => total (fun b => if assignment r = b then w r else 0) pool) rows :=
      total_mono _ _ rows (fun r hr => indicator_ge _ _ pool (h r hr))
    _ = total (load w assignment rows) pool := by
      exact total_comm _ rows pool

/-- Every closed weighted cut bounds the excess of EVERY assignment.
Owners are filtered from the same endpoint's owner list. Duplicating a
label is never interpreted as additional independent owner capacity. -/
theorem cut_excess_lower_bound {α : Type u} (w : α → Nat)
    (assignment : α → Nat) (cap : Nat → Nat) (rows : List α)
    (owners : List Nat) (keep : α → Bool) (ownerKeep : Nat → Bool)
    (hclosed : ∀ r ∈ rows.filter keep,
      assignment r ∈ owners.filter ownerKeep) :
    total w (rows.filter keep) - total cap (owners.filter ownerKeep) ≤
      total (fun b => load w assignment rows b - cap b) owners := by
  have hc := demand_le_pool_load w assignment (rows.filter keep)
    (owners.filter ownerKeep) hclosed
  have hm : total (load w assignment (rows.filter keep)) (owners.filter ownerKeep) ≤
      total (load w assignment rows) (owners.filter ownerKeep) := by
    apply total_mono
    intro b _
    exact total_filter_le _ keep rows
  have hp : total (load w assignment rows) (owners.filter ownerKeep) ≤
      total cap (owners.filter ownerKeep) +
      total (fun b => load w assignment rows b - cap b) (owners.filter ownerKeep) := by
    rw [← total_add]
    apply total_mono
    intro b _
    omega
  have he := total_filter_le
    (fun b => load w assignment rows b - cap b) ownerKeep owners
  omega

abbrev Row := Nat × Nat

/-- The original slot (p,j), at ONE endpoint n. -/
def ValidRow (n : Nat) (tau : Nat → Nat) (r : Row) : Prop :=
  Prime r.1 ∧ r.2 < n/r.1 ∧ 0 < hit n r.1 r.2 ∧
    hit n r.1 r.2 < n ∧ hit n r.1 r.2 < tau r.1 ∧
    ∀ q, Prime q → q ∣ cofactor n r.1 r.2 → ¬ q ∣ n

/-- An actual positive chronological blocker; it is not a relaxed
cover column or an invented acquisition time. -/
def PositiveBlocker (n : Nat) (tau : Nat → Nat) (r : Row) (q : Nat) : Prop :=
  Prime q ∧ q ≠ r.1 ∧ q ∣ cofactor n r.1 r.2 ∧
    0 < tau q ∧ tau q < hit n r.1 r.2

theorem row_has_positive_blocker {n : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) {r : Row} (hr : ValidRow n tau r) :
    ∃ q, PositiveBlocker n tau r q := by
  rcases hr with ⟨hp,hj,hpos,hn,hlate,hseed⟩
  obtain ⟨q,hq,hne,hdiv,_,ht,hs⟩ :=
    cofactor_seed_or_positive (Z := 0) h hp hj hpos hn hlate
      (fun q hq _ => by have := hq.1; omega)
  rcases hs with ⟨_,hqn,_⟩ | ⟨hqpos,_⟩
  · exact False.elim (hseed q hq hdiv hqn)
  · exact ⟨q,hq,hne,hdiv,hqpos,ht⟩

/-- A legal row edge lands on a positive selected mark at this same n. -/
theorem blocker_owner_is_selected {n : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) {r : Row} {q : Nat}
    (hr : ValidRow n tau r) (hq : PositiveBlocker n tau r q) :
    0 < tau q ∧ tau q < hit n r.1 r.2 ∧ Fresh n tau (tau q) := by
  rcases hq with ⟨hp,_,_,hpos,ht⟩
  have hn : tau q < n := Nat.lt_trans ht hr.2.2.2.1
  exact ⟨hpos,ht,((ledger_to_schedule h).owns q hp (tau q) hn).mp rfl |>.1⟩

/-- The actual seed-free delayed rows have a legal assignment. This
prevents the subsequent universal assignment theorem being vacuous. -/
theorem exists_legal_assignment {n : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (rows : List Row)
    (hr : ∀ r ∈ rows, ValidRow n tau r) :
    ∃ sigma : Row → Nat, ∀ r ∈ rows, PositiveBlocker n tau r (sigma r) := by
  classical
  have hex : ∀ r ∈ rows, ∃ q, PositiveBlocker n tau r q :=
    fun r hr' => row_has_positive_blocker h (hr r hr')
  let sigma (r : Row) := if hh : r ∈ rows then Classical.choose (hex r hh) else 0
  refine ⟨sigma,?_⟩
  intro r hr'
  simpa only [sigma,dite_eq_left hr'] using Classical.choose_spec (hex r hr')

/-- Assignment-independent arithmetic cut certificate. Completeness is
over ALL eligible earlier prime labels, so an alternative owner cannot
silently escape the cut. The two band contributions may share rows or
owners only through the explicit same-n row inventory and weights. -/
theorem actual_owner_cut {n : Nat} {tau : Nat → Nat}
    (rows : List Row) (w : Row → Nat) (cap : Nat → Nat)
    (owners : List Nat) (keep : Row → Bool) (ownerKeep : Nat → Bool)
    (hclosed : ∀ r ∈ rows.filter keep, ∀ q,
      PositiveBlocker n tau r q → tau q ∈ owners.filter ownerKeep)
    (sigma : Row → Nat)
    (hlegal : ∀ r ∈ rows, PositiveBlocker n tau r (sigma r)) :
    total w (rows.filter keep) - total cap (owners.filter ownerKeep) ≤
      total (fun b => load w (fun r => tau (sigma r)) rows b - cap b) owners := by
  apply cut_excess_lower_bound
  intro r hr
  have hr' : r ∈ rows := (List.mem_filter.mp hr).1
  exact hclosed r hr (sigma r) (hlegal r hr')

/-- Strict weighted deficit forbids any zero-excess legal assignment. -/
theorem actual_owner_strict_cut {n : Nat} {tau : Nat → Nat}
    (rows : List Row) (w : Row → Nat) (cap : Nat → Nat)
    (owners : List Nat) (keep : Row → Bool) (ownerKeep : Nat → Bool)
    (hclosed : ∀ r ∈ rows.filter keep, ∀ q,
      PositiveBlocker n tau r q → tau q ∈ owners.filter ownerKeep)
    (hdef : total cap (owners.filter ownerKeep) < total w (rows.filter keep))
    (sigma : Row → Nat)
    (hlegal : ∀ r ∈ rows, PositiveBlocker n tau r (sigma r)) :
    0 < total (fun b => load w (fun r => tau (sigma r)) rows b - cap b) owners := by
  have hh := actual_owner_cut rows w cap owners keep ownerKeep hclosed sigma hlegal
  omega

/-- Count equality does not pay a weighted demand. Two rows of weight3
at the same owner of capacity4 leave exactly2 units of unavoidable excess. -/
theorem weighted_reuse_control :
    total (fun _ : Nat => 3) [0,1] - total (fun _ => 4) [1] = 2 ∧
    total (fun b => load (fun _ : Nat => 3) (fun _ => 1) [0,1] b - 4) [1] = 2 := by
  decide

/-- Omitting a legal second owner produces a false cut. Its apparent
deficit is1 although assigning the row to owner2 has zero excess. -/
theorem incomplete_cut_control :
    total (fun _ : Nat => 1) [0] - total (fun _ => 0) [1] = 1 ∧
    total (fun b => load (fun _ : Nat => 1) (fun _ => 2) [0] b -
      (if b = 2 then 1 else 0)) [1,2] = 0 := by
  decide

#print axioms load_conservation
#print axioms cut_excess_lower_bound
#print axioms row_has_positive_blocker
#print axioms blocker_owner_is_selected
#print axioms exists_legal_assignment
#print axioms actual_owner_cut
#print axioms actual_owner_strict_cut
#print axioms weighted_reuse_control
#print axioms incomplete_cut_control
end Erdos460.WeightedOwnerCut
