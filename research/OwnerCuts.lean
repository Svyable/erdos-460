import SeedRetirement

namespace Erdos460.OwnerCuts
open Erdos460.Acquisition Erdos460.SeedRetirement

abbrev Row := Nat × Nat

/-- The actual PR170 eligibility relation: a row is (target prime,slot).
    Its legal labels carry the actual positive acquisition offset. -/
def Legal (n Z R : Nat) (tau : Nat → Nat) (r : Row) (q : Nat) : Prop :=
  Prime q ∧ q ≠ r.1 ∧ q ∣ cofactor n r.1 r.2 ∧ Z < q ∧
  0 < tau q ∧ tau q < hit n r.1 r.2 ∧ R*q < r.1

/-- Every legal row lives on the progression from its actual owner,
    not from a freely chosen congruence representative. -/
theorem legal_owner_progression {n Z R : Nat} {tau : Nat → Nat}
    {r : Row} {q : Nat} (h : Ledger n tau)
    (hj : r.2 < n/r.1) (hd : hit n r.1 r.2 < n)
    (hl : Legal n Z R tau r q) :
    q ∣ hit n r.1 r.2 - tau q := by
  obtain ⟨hq,_,hdiv,_,_,hbefore,_⟩ := hl
  have howner := h.incidence q hq (by omega : tau q < n)
  have hrow : q ∣ n-hit n r.1 r.2 := by
    rw [hit_factor hj]
    obtain ⟨k,hk⟩ := hdiv
    rw [hk]
    refine ⟨r.1*k, ?_⟩
    rw [Nat.mul_left_comm]
  have hh := Nat.dvd_sub howner hrow
  rwa [show n-tau q-(n-hit n r.1 r.2) =
    hit n r.1 r.2-tau q by omega] at hh

/-- All weights are scaled nonnegative integers. The input list is a
    single endpoint's row ledger; no averaging or deduplication. -/
def mass (w : Row → Nat) (pick : Row → Bool) : List Row → Nat
  | [] => 0
  | r::rs => (if pick r then w r else 0) + mass w pick rs

def sumBy (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | b::bs => f b + sumBy f bs

theorem mass_mono (w : Row → Nat) (f g : Row → Bool) :
    ∀ rows : List Row,
      (∀ r ∈ rows, f r = true → g r = true) →
      mass w f rows ≤ mass w g rows
  | [], _ => by simp [mass]
  | r::rs, h => by
    have htail := mass_mono w f g rs (fun z hz => h z (by simp [hz]))
    have hhead := h r (by simp)
    cases hf : f r <;> cases hg : g r <;>
      simp [mass,hf,hg] at hhead ⊢ <;> omega

theorem mass_disjoint_or (w : Row → Nat) (f g : Row → Bool) :
    ∀ rows : List Row,
      (∀ r ∈ rows, ¬ (f r = true ∧ g r = true)) →
      mass w (fun r => f r || g r) rows =
        mass w f rows + mass w g rows
  | [], _ => by simp [mass]
  | r::rs, h => by
    have htail := mass_disjoint_or w f g rs (fun z hz => h z (by simp [hz]))
    have hhead := h r (by simp)
    cases hf : f r <;> cases hg : g r <;>
      simp [mass,hf,hg] at hhead ⊢ <;> omega

def load (w : Row → Nat) (owner : Row → Nat) (rows : List Row) (b : Nat) : Nat :=
  mass w (fun r => decide (owner r=b)) rows

/-- Counting an owner cut once agrees exactly with summing its owner
    loads. Different prime labels with the same offset are NOT distinct
    owner vertices. -/
theorem cut_partition (w : Row → Nat) (owner : Row → Nat)
    (rows : List Row) (U : List Nat) (hn : U.Nodup) :
    mass w (fun r => decide (owner r ∈ U)) rows =
      sumBy (load w owner rows) U := by
  induction U with
  | nil =>
    induction rows with
    | nil => rfl
    | cons r rs ih => simp [mass,sumBy,ih]
  | cons b bs ih =>
    obtain ⟨hnot,hnd⟩ := List.nodup_cons.mp hn
    have he : (fun r : Row => decide (owner r ∈ b::bs)) =
        (fun r => decide (owner r=b) || decide (owner r ∈ bs)) := by
      funext r
      by_cases h : owner r=b <;> simp [h]
    rw [he,sumBy,← ih hnd]
    unfold load
    apply mass_disjoint_or
    intro r _ hr
    have h₁ : owner r=b := of_decide_eq_true hr.1
    have h₂ : owner r ∈ bs := of_decide_eq_true hr.2
    exact hnot (h₁ ▸ h₂)

theorem sum_capacity_excess (c l : Nat → Nat) (U : List Nat) :
    sumBy l U ≤ sumBy c U + sumBy (fun b => l b-c b) U := by
  induction U with
  | nil => simp [sumBy]
  | cons b bs ih =>
    simp only [sumBy]
    omega

/-- Owner-cut obstruction on the SAME endpoint, for EVERY legal
    indivisible assignment sigma. A row is forced when all its legal
    labels map to actual offsets in U. A supplied Boolean selector
    may underapproximate this exact forced set, never overapproximate. -/
theorem actual_owner_cut_lower {n Z R : Nat} {tau : Nat → Nat}
    (rows : List Row) (w : Row → Nat) (cap : Nat → Nat)
    (U : List Nat) (hn : U.Nodup) (forced : Row → Bool)
    (hforced : ∀ r ∈ rows, forced r = true →
      ∀ q, Legal n Z R tau r q → tau q ∈ U)
    (sigma : Row → Nat)
    (hlegal : ∀ r ∈ rows, Legal n Z R tau r (sigma r)) :
    mass w forced rows - sumBy cap U ≤
      sumBy (fun b => load w (fun r => tau (sigma r)) rows b-cap b) U := by
  let owner (r : Row) := tau (sigma r)
  have hm := mass_mono w forced (fun r => decide (owner r ∈ U)) rows (by
    intro r hr hf
    exact decide_eq_true (hforced r hr hf (sigma r) (hlegal r hr)))
  rw [cut_partition w owner rows U hn] at hm
  have hc := sum_capacity_excess cap (load w owner rows) U
  change mass w forced rows - sumBy cap U ≤
    sumBy (fun b => load w owner rows b-cap b) U
  omega

/-- Fractional tickets can split this weight-two row across capacities
    one and one. Any indivisible assignment has one unit excess.
    Thus passing every fractional cut is not the original PR170 target. -/
theorem indivisible_gap (b : Nat) (hb : b=1 ∨ b=2) :
    (if b=1 then 2 else 0)-1 + ((if b=2 then 2 else 0)-1) = 1 := by
  rcases hb with rfl|rfl <;> decide

#print axioms legal_owner_progression
#print axioms mass_mono
#print axioms mass_disjoint_or
#print axioms cut_partition
#print axioms sum_capacity_excess
#print axioms actual_owner_cut_lower
#print axioms indivisible_gap
end Erdos460.OwnerCuts
