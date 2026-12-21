import ShortOwnerSpacing

namespace Erdos460.PathGapBudget

/-- Each entry pays for one gap. The cover may omit every unoccupied gap. -/
def coverCost (n : Nat) (gs : List Nat) : Nat :=
  (gs.map (fun g => n - g)).prod

private theorem split_owners (es : List Edge) (g : Nat) :
    (es.map Edge.owner).prod =
    ((es.filter (fun e => e.gap == g)).map Edge.owner).prod *
    ((es.filter (fun e => e.gap != g)).map Edge.owner).prod := by
  induction es with
  | nil => simp
  | cons e es ih =>
    by_cases h : e.gap = g
    · simp [h, ih, Nat.mul_assoc]
    · simp [h, ih, Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_comm]

/-- Within one bucket the target decodes the owner. Cross-bucket reuse is free. -/
private theorem bucket_pairwise {g : Nat} (es : List Edge)
    (h : ∀ e ∈ es, e.owner < e.target ∧ e.gap = g)
    (ht : es.Pairwise (fun e f => e.target ≠ f.target))
    (hc : ∀ e ∈ es, ∀ f ∈ es, e.owner ≠ f.owner → e.owner.Coprime f.owner) :
    (es.map Edge.owner).Pairwise Nat.Coprime := by
  induction es with
  | nil => simp
  | cons e es ih =>
    obtain ⟨hne, tail⟩ := List.pairwise_cons.mp ht
    simp only [List.map_cons, List.pairwise_cons]
    constructor
    · intro p hp
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hp
      apply hc e (by simp) f (by simp [hf])
      intro eq
      apply hne f hf
      obtain ⟨el,eg⟩ := h e (by simp)
      obtain ⟨fl,fg⟩ := h f (by simp [hf])
      unfold Edge.gap at eg fg
      omega
    · exact ih (fun f hf => h f (by simp [hf])) tail
        (fun f hf a ha => hc f (by simp [hf]) a (by simp [ha]))

/-- Pool all bands at the same endpoint. No lower cutoff on owners, no parity
assumption, and no limit on how often an owner appears in different gaps. -/
theorem reuse_cover_dvd {n : Nat} (gs : List Nat) (es : List Edge)
    (h : ∀ e ∈ es, e.owner < e.target ∧ e.target ≤ n ∧ e.owner ∣ n - e.target)
    (cover : ∀ e ∈ es, e.gap ∈ gs)
    (ht : es.Pairwise (fun e f => e.target ≠ f.target))
    (hc : ∀ e ∈ es, ∀ f ∈ es, e.owner ≠ f.owner → e.owner.Coprime f.owner) :
    (es.map Edge.owner).prod ∣ coverCost n gs := by
  induction gs generalizing es with
  | nil =>
    cases es with
    | nil => simp
    | cons e es => exact False.elim (List.not_mem_nil (cover e (by simp)))
  | cons g gs ih =>
    let xs := es.filter (fun e => e.gap == g)
    let ys := es.filter (fun e => e.gap != g)
    have sx : ∀ e ∈ xs, e ∈ es := fun _ he => (List.mem_filter.mp he).1
    have sy : ∀ e ∈ ys, e ∈ es := fun _ he => (List.mem_filter.mp he).1
    have eq : ∀ e ∈ xs, e.gap = g := fun _ he => beq_iff_eq.mp (List.mem_filter.mp he).2
    have hp := bucket_pairwise xs (g := g)
      (fun e he => ⟨(h e (sx e he)).1, eq e he⟩) (ht.filter _)
      (fun e he f hf => hc e (sx e he) f (sx f hf))
    have dx := gap_bucket_product_dvd xs (n := n) (g := g) (fun e he => by
      obtain ⟨ha,hb,hd⟩ := h e (sx e he)
      exact ⟨Nat.le_of_lt ha,hb,hd,eq e he⟩) hp
    have dy := ih ys (fun e he => h e (sy e he)) (fun e he => by
      have ne : e.gap ≠ g := by simpa using (List.mem_filter.mp he).2
      exact (List.mem_cons.mp (cover e (sy e he))).resolve_left ne)
      (ht.filter _) (fun e he f hf => hc e (sy e he) f (sy f hf))
    rw [split_owners es g]
    exact Nat.mul_dvd_mul dx dy

/-- Any divisor of the budget coprime to the owners can be charged as well.
For example, take W to be a large power of two for odd owners. -/
theorem reuse_wheel_dvd {n W : Nat} (gs : List Nat) (es : List Edge)
    (h : ∀ e ∈ es, e.owner < e.target ∧ e.target ≤ n ∧ e.owner ∣ n - e.target)
    (cover : ∀ e ∈ es, e.gap ∈ gs)
    (ht : es.Pairwise (fun e f => e.target ≠ f.target))
    (hc : ∀ e ∈ es, ∀ f ∈ es, e.owner ≠ f.owner → e.owner.Coprime f.owner)
    (hw : ∀ e ∈ es, W.Coprime e.owner) :
    (es.map Edge.owner).prod * Nat.gcd W (coverCost n gs) ∣ coverCost n gs := by
  have cp := coprime_prod W (es.map Edge.owner) (fun p hp => by
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
    exact hw e he)
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd
    (Nat.Coprime.coprime_dvd_right (Nat.gcd_dvd_left W _) cp.symm)
    (reuse_cover_dvd gs es h cover ht hc) (Nat.gcd_dvd_right _ _)

/-- All bands pay together. The owner product includes multiplicities. -/
theorem same_endpoint_reuse {n H W : Nat} (bs : List Band)
    (hn : 2 * H < n)
    (h : ∀ e ∈ packetEdges bs, e.owner < e.target ∧ e.target ≤ n ∧
      e.owner ∣ n - e.target ∧ e.gap % 2 = 0)
    (ht : (short H (packetEdges bs)).Pairwise (fun e f => e.target ≠ f.target))
    (hc : ∀ e ∈ short H (packetEdges bs), ∀ f ∈ short H (packetEdges bs),
      e.owner ≠ f.owner → e.owner.Coprime f.owner)
    (hw : ∀ e ∈ short H (packetEdges bs), W.Coprime e.owner) :
    lower H bs * Nat.gcd W (parityBudget n H) ≤ parityBudget n H := by
  let gs := (List.range H).map (fun i => 2 * (i+1))
  have cost : coverCost n gs = parityBudget n H := by
    simp [coverCost, gs, parityBudget, Function.comp_def]
  have dvd := reuse_wheel_dvd (n := n) (W := W) gs (short H (packetEdges bs))
    (fun e he => by
      obtain ⟨a,b,c,_⟩ := h e (List.mem_filter.mp he).1
      exact ⟨a,b,c⟩)
    (fun e he => by
      obtain ⟨he',hs⟩ := List.mem_filter.mp he
      have le : e.gap ≤ 2 * H := of_decide_eq_true hs
      obtain ⟨lt,_,_,even⟩ := h e he'
      have pos : 0 < e.gap := by unfold Edge.gap; omega
      exact List.mem_map.mpr ⟨e.gap / 2 - 1,List.mem_range.mpr (by omega),by omega⟩)
    ht hc hw
  rw [cost] at dvd
  exact Nat.le_trans (Nat.mul_le_mul_right _ (lower_le H bs (fun e he => (h e he).2.2.2)))
    (Nat.le_of_dvd (parityBudget_pos hn) dvd)

-- Owner 3 repeats below H = 4. All eight units of the 2-part are unavailable.
example : (([⟨3,5⟩,⟨3,11⟩] : List Edge).map Edge.owner).prod *
    Nat.gcd 8 (coverCost 14 [2,8]) = coverCost 14 [2,8] := by decide +kernel
example : ¬ (3*3 ∣ coverCost 14 [2]) := by decide +kernel
example : coverCost 0 [] = 1 := by decide +kernel
example : coverCost 5 [2] = 3 := by decide +kernel

#print axioms reuse_cover_dvd
#print axioms reuse_wheel_dvd
#print axioms same_endpoint_reuse
end Erdos460.PathGapBudget
