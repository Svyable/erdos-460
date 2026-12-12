import DyadicPrimeReuse

namespace Erdos460.DyadicCore
open Erdos460.Acquisition Erdos460.OwnerCuts Erdos460.DyadicPrimeReuse

abbrev Key := Nat × Nat

def keyRows (rows : List Row) (assign : Row → Key) (k : Key) : List Row :=
  rows.filter (fun r => decide (assign r = k))

private theorem filter_eq_on (f g : Row → Bool) (rows : List Row)
    (h : ∀ r ∈ rows, f r = g r) : rows.filter f = rows.filter g := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    rw [List.filter_cons, List.filter_cons, h r (by simp),
      ih (fun s hs => h s (by simp [hs]))]

private theorem mass_append (w : Row → Nat) (pick : Row → Bool)
    (xs ys : List Row) : mass w pick (xs ++ ys) = mass w pick xs + mass w pick ys := by
  induction xs with
  | nil => simp [mass]
  | cons r rs ih => simp only [List.cons_append, mass, ih]; omega

private theorem mass_partition (w : Row → Nat) (pick edge : Row → Bool)
    (rows : List Row) : mass w pick rows =
      mass w pick (rows.filter edge) + mass w pick (rows.filter (fun r => !edge r)) := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    cases he : edge r <;> simp [List.filter_cons, he, mass] <;> omega

private theorem mass_pick (w : Row → Nat) (pick : Row → Bool) (rows : List Row) :
    mass (fun r => if pick r then w r else 0) (fun _ => true) rows = mass w pick rows := by
  induction rows with
  | nil => rfl
  | cons r rs ih => simp [mass, ih]

/-- A deletion certificate remembers the actual key of each removed row.
The remaining rows have the ORIGINAL edge predicate, not a chosen assignment. -/
structure Certificate (edge : Key → Row → Bool) (K : Nat)
    (keys : List Key) (rows : List Row) where
  remaining : List Row
  deleted : List Row
  assign : Row → Key
  remaining_sublist : remaining.Sublist rows
  deleted_subset : ∀ r ∈ deleted, r ∈ rows
  assigned : ∀ r ∈ deleted, assign r ∈ keys ∧ edge (assign r) r = true
  cap : ∀ k, (keyRows deleted assign k).length ≤ K
  partition : ∀ w pick, mass w pick rows = mass w pick remaining + mass w pick deleted
  heavy : ∀ k ∈ keys, (∃ r ∈ remaining, edge k r = true) →
    K < (remaining.filter (edge k)).length

/-- Generalize the prime-only peeling in Lab #208 to pair keys. The deleted
list is grouped in deletion order, hence subset rather than sublist is
the correct invariant. Exact mass conservation retains multiplicities. -/
theorem core_exists (edge : Key → Row → Bool) (K : Nat)
    (keys : List Key) (hnd : keys.Nodup) (rows : List Row) :
    Nonempty (Certificate edge K keys rows) := by
  classical
  by_cases hex : ∃ k ∈ keys, (rows.filter (edge k)).length ≤ K
  · obtain ⟨k,hk,hcount⟩ := hex
    have hlen : (keys.erase k).length < keys.length := by
      rw [List.length_erase_of_mem hk]
      have hp := List.length_pos_of_mem hk
      omega
    let front := rows.filter (edge k)
    obtain ⟨c⟩ := core_exists edge K (keys.erase k) (hnd.erase k)
      (rows.filter (fun r => !edge k r))
    let assign (r : Row) := if edge k r then k else c.assign r
    have hfront (r : Row) (hr : r ∈ front) : edge k r = true :=
      (List.mem_filter.mp hr).2
    have hback (r : Row) (hr : r ∈ c.deleted) : edge k r = false := by
      have hh := (List.mem_filter.mp (c.deleted_subset r hr)).2
      cases he : edge k r <;> simp [he] at hh ⊢
    have hneq (r : Row) (hr : r ∈ c.deleted) : c.assign r ≠ k := by
      intro he
      exact hnd.not_mem_erase (he ▸ (c.assigned r hr).1)
    refine ⟨{
      remaining := c.remaining
      deleted := front ++ c.deleted
      assign := assign
      remaining_sublist := c.remaining_sublist.trans List.filter_sublist
      deleted_subset := ?_
      assigned := ?_
      cap := ?_
      partition := ?_
      heavy := ?_ }⟩
    · intro r hr
      rcases List.mem_append.mp hr with hf | hb
      · exact (List.mem_filter.mp hf).1
      · exact (List.mem_filter.mp (c.deleted_subset r hb)).1
    · intro r hr
      rcases List.mem_append.mp hr with hf | hb
      · have he := hfront r hf
        simp [assign,he,hk]
      · have he := hback r hb
        have hh := c.assigned r hb
        exact ⟨by simpa [assign,he] using List.erase_subset hh.1,
          by simpa [assign,he] using hh.2⟩
    · intro x
      unfold keyRows
      rw [List.filter_append]
      have hf : front.filter (fun r => decide (assign r=x)) =
          front.filter (fun _ => decide (k=x)) :=
        filter_eq_on _ _ _ (fun r hr => by simp [assign,hfront r hr])
      have hb : c.deleted.filter (fun r => decide (assign r=x)) =
          keyRows c.deleted c.assign x :=
        filter_eq_on _ _ _ (fun r hr => by simp [assign,hback r hr])
      rw [hf,hb]
      by_cases hx : x=k
      · subst x
        have hz : keyRows c.deleted c.assign k = [] := by
          unfold keyRows
          rw [filter_eq_on _ (fun _ => false) _ (fun r hr => by simp [hneq r hr])]
          simp
        simp [hz,front,hcount]
      · have hne : k ≠ x := Ne.symm hx
        simpa [hne] using c.cap x
    · intro w pick
      have hp := mass_partition w pick (edge k) rows
      have hc := c.partition w pick
      rw [mass_append]
      change mass w pick rows = mass w pick c.remaining +
        (mass w pick front + mass w pick c.deleted)
      change mass w pick rows = mass w pick front +
        mass w pick (rows.filter (fun r => !edge k r)) at hp
      omega
    · intro x hx he
      by_cases h : x=k
      · subst x
        obtain ⟨r,hr,her⟩ := he
        have hh := (List.mem_filter.mp (c.remaining_sublist.subset hr)).2
        simp [her] at hh
      · exact c.heavy x ((hnd.mem_erase_iff).mpr ⟨h,hx⟩) he
  · refine ⟨{
      remaining := rows
      deleted := []
      assign := fun _ => (0,0)
      remaining_sublist := List.Sublist.refl rows
      deleted_subset := by simp
      assigned := by simp
      cap := by simp [keyRows]
      partition := by intro w pick; simp [mass]
      heavy := ?_ }⟩
    intro k hk _
    have hh : ¬ (rows.filter (edge k)).length ≤ K := fun hc => hex ⟨k,hk,hc⟩
    omega
termination_by keys.length
decreasing_by exact hlen

noncomputable def edge (n Z R : Nat) (tau : Nat → Nat) (k : Key) (r : Row) : Bool :=
  @decide (Legal n Z R tau r k.1 ∧ r.1.log2 = k.2) (Classical.propDecidable _)

/-- One residual works for every weighted cut. A legal edge is preserved
by definition; a surviving row cannot touch a low-degree key in its own
target bucket. The deletion budget is the dyadic estimate of PR #206.
Unlike assignment-based filtering, this conclusion quantifies ALL legal labels. -/
theorem legal_dyadic_core {n Z R D K : Nat} {tau : Nat → Nat}
    (hn : 0 < n) (hR : 0 < R) (hz : R ≤ Z)
    (keys : List Key) (hnd : keys.Nodup)
    (rows : List Row) (w : Row → Nat)
    (hrow : ∀ r ∈ rows, r.1 ≤ n ∧ r.1*w r ≤ D*r.1.log2)
    (hcomplete : ∀ r ∈ rows, ∀ q, Legal n Z R tau r q → (q,r.1.log2) ∈ keys) :
    ∃ rem : List Row, rem.Sublist rows ∧
      (∀ r ∈ rem, ∀ q, Legal n Z R tau r q →
        K < (rem.filter (edge n Z R tau (q,r.1.log2))).length) ∧
      (∀ pick : Row → Bool, R*mass w pick rows ≤
        32*D*K*n.log2 + R*mass w pick rem) := by
  classical
  obtain ⟨c⟩ := core_exists (edge n Z R tau) K keys hnd rows
  let sigma (r : Row) := (c.assign r).1
  have hlegal (r : Row) (hr : r ∈ c.deleted) :
      Legal n Z R tau r (sigma r) ∧ r.1.log2 = (c.assign r).2 := by
    simpa [edge,sigma] using (c.assigned r hr).2
  let qs := (List.range (n+1)).filter (fun q => decide (q ∈ c.deleted.map sigma))
  have hqs : qs.Nodup := List.Pairwise.filter _ (List.nodup_range (n := n+1))
  have hinv (r : Row) (hr : r ∈ c.deleted) : sigma r ∈ qs := by
    have hl := (hlegal r hr).1
    have hp := (hrow r (c.deleted_subset r hr)).1
    have hm := Nat.mul_le_mul_right (sigma r) hR
    rw [Nat.one_mul] at hm
    have hs := hl.2.2.2.2.2.2
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),
      decide_eq_true (List.mem_map.mpr ⟨r,hr,rfl⟩)⟩
  have hused (q : Nat) (hq : q ∈ qs) : ∃ r ∈ c.deleted, sigma r=q :=
    List.mem_map.mp (of_decide_eq_true (List.mem_filter.mp hq).2)
  have hcap (q : Nat) (_hq : q ∈ qs) (m : Nat) :
      (assignedBuckets sigma c.deleted q m).length ≤ K := by
    have he : assignedBuckets sigma c.deleted q m = keyRows c.deleted c.assign (q,m) := by
      unfold assignedBuckets keyRows
      apply filter_eq_on
      intro r hr
      have hm := (hlegal r hr).2
      by_cases he : c.assign r = (q,m)
      · simp [sigma,hm,he]
      · have hn : ¬ ((c.assign r).1=q ∧ (c.assign r).2=m) := by
          intro hh
          exact he (Prod.ext hh.1 hh.2)
        simp [sigma,hm,he,hn]
    rw [he]
    exact c.cap (q,m)
  refine ⟨c.remaining,c.remaining_sublist,?_,?_⟩
  · intro r hr q hl
    exact c.heavy (q,r.1.log2) (hcomplete r (c.remaining_sublist.subset hr) q hl)
      ⟨r,hr,by simp [edge,hl]⟩
  · intro pick
    let wp (r : Row) := if pick r then w r else 0
    have hb := bounded_assignment_buckets (D := D) (K := K) hn hR hz
      c.deleted wp sigma qs hqs hinv hused hcap (by
        intro r hr
        obtain ⟨hp,hw⟩ := hrow r (c.deleted_subset r hr)
        have hle : wp r ≤ w r := by dsimp [wp]; split <;> omega
        exact ⟨(hlegal r hr).1,hp,(Nat.mul_le_mul_left r.1 hle).trans hw⟩)
    have hmass := mass_pick w pick c.deleted
    change mass wp (fun _ => true) c.deleted = mass w pick c.deleted at hmass
    rw [hmass] at hb
    have hp := c.partition w pick
    rw [hp,Nat.mul_add]
    omega

#print axioms core_exists
#print axioms legal_dyadic_core

end Erdos460.DyadicCore
