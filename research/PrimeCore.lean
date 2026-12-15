import PrimeMultiplicity

/-! Existence of a complete-neighborhood high-degree core. A low-degree
prime is used once to delete ALL its current neighbors. The certificate
partitions every row weight, so the deletion budget is uniform over cuts. -/
namespace Erdos460.PrimeCore
open Erdos460.Acquisition Erdos460.OwnerCuts Erdos460.PrimeMultiplicity

private theorem sum_congr (f g : Nat → Nat) :
    ∀ qs : List Nat, (∀ q ∈ qs, f q = g q) → sumBy f qs = sumBy g qs
  | [], _ => rfl
  | q::qs, h => by
      rw [sumBy, sumBy, h q (by simp)]
      rw [sum_congr f g qs (fun p hp => h p (by simp [hp]))]

private theorem mass_partition (w : Row → Nat) (edge : Row → Bool) :
    ∀ rows : List Row, mass w (fun _ => true) rows =
      mass w (fun _ => true) (rows.filter edge) +
      mass w (fun _ => true) (rows.filter (fun r => !edge r))
  | [] => rfl
  | r::rs => by
      have ht := mass_partition w edge rs
      cases he : edge r <;> simp [List.filter_cons, he, mass] at ht ⊢ <;> omega

private theorem mass_pick (w : Row → Nat) (pick : Row → Bool) :
    ∀ rows : List Row,
      mass (fun r => if pick r then w r else 0) (fun _ => true) rows =
        mass w pick rows
  | [] => rfl
  | r::rs => by
      change (if pick r then w r else 0) +
        mass (fun r => if pick r then w r else 0) (fun _ => true) rs =
          (if pick r then w r else 0) + mass w pick rs
      rw [mass_pick w pick rs]

/-- The deleted fibres are disjoint as weighted multisets. Their prime labels
are distinct, even when several of those labels have the same actual owner. -/
structure Certificate (edge : Nat → Row → Bool) (K : Nat)
    (qs : List Nat) (rows : List Row) where
  remaining : List Row
  labels : List Nat
  fibre : Nat → List Row
  remaining_sublist : remaining.Sublist rows
  labels_subset : labels ⊆ qs
  labels_nodup : labels.Nodup
  fibre_sublist : ∀ q ∈ labels, (fibre q).Sublist rows
  fibre_length : ∀ q ∈ labels, (fibre q).length ≤ K
  fibre_edge : ∀ q ∈ labels, ∀ r ∈ fibre q, edge q r = true
  partition : ∀ w : Row → Nat,
    mass w (fun _ => true) rows = mass w (fun _ => true) remaining +
      sumBy (fun q => mass w (fun _ => true) (fibre q)) labels
  heavy : ∀ q ∈ qs, (∃ r ∈ remaining, edge q r = true) →
    K < (remaining.filter (edge q)).length

/-- Finite peeling exists; no certificate is supplied as a hypothesis.
The recursion removes one inventory label at each step, including degree zero.
All edges incident to surviving rows are the original edges. -/
theorem core_exists (edge : Nat → Row → Bool) (K : Nat)
    (qs : List Nat) (hnd : qs.Nodup) (rows : List Row) :
    Nonempty (Certificate edge K qs rows) := by
  classical
  by_cases hex : ∃ q ∈ qs, (rows.filter (edge q)).length ≤ K
  · obtain ⟨q,hq,hcount⟩ := hex
    have hlen : (qs.erase q).length < qs.length := by
      rw [List.length_erase_of_mem hq]
      have hp := List.length_pos_of_mem hq
      omega
    obtain ⟨c⟩ := core_exists edge K (qs.erase q) (hnd.erase q)
      (rows.filter (fun r => !edge q r))
    have hnot : q ∉ c.labels := fun hh =>
      hnd.not_mem_erase (c.labels_subset hh)
    let fs (p : Nat) := if p = q then rows.filter (edge q) else c.fibre p
    have hfs : ∀ p ∈ c.labels, fs p = c.fibre p := by
      intro p hp
      have he : p ≠ q := by intro he; exact hnot (he ▸ hp)
      simp [fs, he]
    refine ⟨{
      remaining := c.remaining
      labels := q::c.labels
      fibre := fs
      remaining_sublist := c.remaining_sublist.trans List.filter_sublist
      labels_subset := ?_
      labels_nodup := List.nodup_cons.mpr ⟨hnot,c.labels_nodup⟩
      fibre_sublist := ?_
      fibre_length := ?_
      fibre_edge := ?_
      partition := ?_
      heavy := ?_ }⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hq
      · exact List.erase_subset (c.labels_subset hp)
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · simpa [fs] using (List.filter_sublist (p := edge q) (l := rows))
      · rw [hfs p hp]
        exact (c.fibre_sublist p hp).trans List.filter_sublist
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · simpa [fs] using hcount
      · rw [hfs p hp]
        exact c.fibre_length p hp
    · intro p hp r hr
      rcases List.mem_cons.mp hp with rfl | hp
      · have hh : r ∈ rows.filter (edge q) := by simpa [fs] using hr
        exact (List.mem_filter.mp hh).2
      · rw [hfs p hp] at hr
        exact c.fibre_edge p hp r hr
    · intro w
      have hp := mass_partition w (edge q) rows
      have hc := c.partition w
      have hs := sum_congr
        (fun p => mass w (fun _ => true) (fs p))
        (fun p => mass w (fun _ => true) (c.fibre p)) c.labels
        (fun p hp => congrArg (mass w (fun _ => true)) (hfs p hp))
      change mass w (fun _ => true) rows = mass w (fun _ => true) c.remaining +
        (mass w (fun _ => true) (fs q) +
          sumBy (fun p => mass w (fun _ => true) (fs p)) c.labels)
      rw [hs, show fs q = rows.filter (edge q) by simp [fs]]
      omega
    · intro p hp he
      by_cases hpq : p = q
      · subst p
        obtain ⟨r,hr,her⟩ := he
        have hh := List.mem_filter.mp (c.remaining_sublist.subset hr)
        simp [her] at hh
      · exact c.heavy p ((hnd.mem_erase_iff).mpr ⟨hpq,hp⟩) he
  · refine ⟨{
      remaining := rows
      labels := []
      fibre := fun _ => []
      remaining_sublist := List.Sublist.refl rows
      labels_subset := by simp
      labels_nodup := by simp
      fibre_sublist := by simp
      fibre_length := by simp
      fibre_edge := by simp
      partition := by intro w; simp [sumBy]
      heavy := ?_ }⟩
    intro q hq _
    have hh : ¬ (rows.filter (edge q)).length ≤ K := fun hc => hex ⟨q,hq,hc⟩
    omega
termination_by qs.length
decreasing_by exact hlen

/-- The full arithmetic edge relation, without dropping inconvenient owners. -/
noncomputable def legalEdge (n Z R : Nat) (tau : Nat → Nat)
    (q : Nat) (r : Row) : Bool :=
  @decide (Legal n Z R tau r q) (Classical.propDecidable _)

/-- One core works for EVERY Boolean row selector. The inventory contains
every actual legal label of every original row, so the degree conclusion
quantifies over the complete legal neighborhood, not a chosen assignment. -/
theorem legal_core_exists {n Z R D K : Nat} {tau : Nat → Nat}
    (hn : 0 < n) (hR : 0 < R) (hz : R ≤ Z)
    (qs : List Nat) (hnd : qs.Nodup) (hprime : ∀ q ∈ qs, Prime q)
    (rows : List Row) (w : Row → Nat)
    (hrow : ∀ r ∈ rows, r.1 ≤ n ∧ r.1*w r ≤ D*r.1.log2)
    (hcomplete : ∀ r ∈ rows, ∀ q, Legal n Z R tau r q → q ∈ qs) :
    ∃ remaining : List Row, remaining.Sublist rows ∧
      (∀ r ∈ remaining, ∀ q, Legal n Z R tau r q →
        K < (remaining.filter (legalEdge n Z R tau q)).length) ∧
      (∀ pick : Row → Bool,
        R*mass w pick rows ≤ 8*D*K*n.log2 + R*mass w pick remaining) := by
  classical
  obtain ⟨c⟩ := core_exists (legalEdge n Z R tau) K qs hnd rows
  refine ⟨c.remaining,c.remaining_sublist,?_,?_⟩
  · intro r hr q hl
    exact c.heavy q (hcomplete r (c.remaining_sublist.subset hr) q hl)
      ⟨r,hr,by simpa [legalEdge] using hl⟩
  · intro pick
    let wp (r : Row) := if pick r then w r else 0
    have hb := bounded_label_mass hn hR hz c.labels c.labels_nodup
      (fun q hq => hprime q (c.labels_subset hq)) c.fibre wp c.fibre_length (by
        intro q hq r hr
        have hl : Legal n Z R tau r q := by
          simpa [legalEdge] using c.fibre_edge q hq r hr
        obtain ⟨hp,hw⟩ := hrow r ((c.fibre_sublist q hq).subset hr)
        refine ⟨hl,hp,?_⟩
        have hle : wp r ≤ w r := by dsimp [wp]; split <;> omega
        exact Nat.le_trans (Nat.mul_le_mul_left r.1 hle) hw)
    have hp := c.partition wp
    have hmass (rs : List Row) : mass wp (fun _ => true) rs = mass w pick rs :=
      mass_pick w pick rs
    rw [← hmass rows, hp, Nat.mul_add, hmass c.remaining]
    omega

/-- Canonical complete inventory: every prime at most n. Completeness follows
from the actual legal separation R*q < p ≤ n, rather than a caller premise. -/
theorem canonical_core_exists {n Z R D K : Nat} {tau : Nat → Nat}
    (hn : 0 < n) (hR : 0 < R) (hz : R ≤ Z)
    (rows : List Row) (w : Row → Nat)
    (hrow : ∀ r ∈ rows, r.1 ≤ n ∧ r.1*w r ≤ D*r.1.log2) :
    ∃ remaining : List Row, remaining.Sublist rows ∧
      (∀ r ∈ remaining, ∀ q, Legal n Z R tau r q →
        K < (remaining.filter (legalEdge n Z R tau q)).length) ∧
      (∀ pick : Row → Bool,
        R*mass w pick rows ≤ 8*D*K*n.log2 + R*mass w pick remaining) := by
  classical
  let qs := (List.range (n+1)).filter (fun q => decide (Prime q))
  have hnd : qs.Nodup := List.Pairwise.filter _ (List.nodup_range (n := n+1))
  apply legal_core_exists hn hR hz qs hnd
    (fun q hq => of_decide_eq_true (List.mem_filter.mp hq).2) rows w hrow
  intro r hr q hl
  obtain ⟨hq,_,_,_,_,_,hsep⟩ := hl
  have hp := (hrow r hr).1
  have hm := Nat.mul_le_mul_right q hR
  rw [Nat.one_mul] at hm
  apply List.mem_filter.mpr
  exact ⟨List.mem_range.mpr (by omega),decide_eq_true hq⟩

/-- With blocker primes larger than the slot window, degree in the full
legal neighborhood counts distinct target primes, without a factor J. -/
theorem legal_fibre_distinct_targets {n Z R J q : Nat} {tau : Nat → Nat}
    (hJ : J ≤ Z) (rows : List Row) (hnd : rows.Nodup)
    (hwindow : ∀ r ∈ rows, r.2 < J ∧ r.2 < n/r.1)
    (hne : ∃ r ∈ rows, Legal n Z R tau r q) :
    ((rows.filter (legalEdge n Z R tau q)).map Prod.fst).Nodup := by
  classical
  obtain ⟨r,_,hl⟩ := hne
  have hqZ := hl.2.2.2.1
  apply label_fibre_distinct_targets (by omega : J < q)
    (rows.filter (legalEdge n Z R tau q)) (List.Pairwise.filter _ hnd)
  intro s hs
  obtain ⟨hsm,hse⟩ := List.mem_filter.mp hs
  have hlegal : Legal n Z R tau s q := by simpa [legalEdge] using hse
  exact ⟨(hwindow s hsm).1,(hwindow s hsm).2,hlegal.2.2.1⟩

#print axioms core_exists
#print axioms legal_core_exists
#print axioms canonical_core_exists
#print axioms legal_fibre_distinct_targets
end Erdos460.PrimeCore
