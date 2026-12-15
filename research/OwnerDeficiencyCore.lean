import PrimeReuseCore

namespace Erdos460.OwnerDeficiencyCore
open Erdos460.Acquisition Erdos460.OwnerCuts Erdos460.PrimeReuseCore

def neighbor (edge : Row → Nat → Bool) (rows : List Row)
    (pick : Row → Bool) (b : Nat) : Bool :=
  rows.any (fun r => pick r && edge r b)

def capacity (edge : Row → Nat → Bool) (rows : List Row)
    (pick : Row → Bool) (c : Nat → Nat) (owners : List Nat) : Nat :=
  sumBy (fun b => if neighbor edge rows pick b then c b else 0) owners

def deficit (edge : Row → Nat → Bool) (rows : List Row)
    (pick : Row → Bool) (w : Row → Nat) (c : Nat → Nat)
    (owners : List Nat) : Nat :=
  mass w pick rows - capacity edge rows pick c owners

def AllCuts (edge : Row → Nat → Bool) (rows : List Row)
    (w : Row → Nat) (c : Nat → Nat) (owners : List Nat) (T : Nat) : Prop :=
  ∀ pick : Row → Bool, deficit edge rows pick w c owners ≤ T

theorem mass_split (rows : List Row) (w : Row → Nat) (pick f : Row → Bool) :
    mass w pick rows = mass w pick (rows.filter f) +
      mass w pick (rows.filter fun r => !f r) := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    cases h : f r <;> simp [List.filter,h,mass] at ih ⊢ <;> omega

theorem mass_filter_eq (rows : List Row) (w : Row → Nat) (pick f : Row → Bool) :
    mass w pick (rows.filter f) = mass w (fun r => pick r && f r) rows := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    cases h : f r <;> simp [List.filter,h,mass,ih]

theorem neighbor_filter_eq (edge : Row → Nat → Bool) (rows : List Row)
    (pick f : Row → Bool) (b : Nat) :
    neighbor edge (rows.filter f) pick b =
      neighbor edge rows (fun r => pick r && f r) b := by
  unfold neighbor
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    cases h : f r <;> simp [List.filter,h,List.any_cons,ih]

theorem cap_filter_eq (edge : Row → Nat → Bool) (rows : List Row)
    (pick f : Row → Bool) (c : Nat → Nat) (owners : List Nat) :
    capacity edge (rows.filter f) pick c owners =
      capacity edge rows (fun r => pick r && f r) c owners := by
  unfold capacity
  induction owners with
  | nil => rfl
  | cons b bs ih => simp only [sumBy,neighbor_filter_eq]

theorem neighbor_subset {edge : Row → Nat → Bool} {rows rest : List Row}
    (hsub : ∀ r ∈ rest, r ∈ rows) (pick : Row → Bool) {b : Nat}
    (h : neighbor edge rest pick b = true) :
    neighbor edge rows pick b = true := by
  obtain ⟨r,hr,he⟩ := List.any_eq_true.mp h
  exact List.any_eq_true.mpr ⟨r,hsub r hr,he⟩

theorem cap_mono {edge : Row → Nat → Bool} {rows rest : List Row}
    (hsub : ∀ r ∈ rest, r ∈ rows) (pick : Row → Bool)
    (c : Nat → Nat) (owners : List Nat) :
    capacity edge rest pick c owners ≤ capacity edge rows pick c owners := by
  unfold capacity
  induction owners with
  | nil => simp [sumBy]
  | cons b bs ih =>
    have hh := fun h => neighbor_subset (edge:=edge) hsub pick (b:=b) h
    cases h₁ : neighbor edge rest pick b <;>
      cases h₂ : neighbor edge rows pick b <;>
      simp [sumBy,h₁,h₂] at hh ⊢ <;> omega

theorem cap_drop_one {edge : Row → Nat → Bool} {rows rest : List Row}
    (hsub : ∀ r ∈ rest, r ∈ rows) (pick : Row → Bool)
    (c : Nat → Nat) (owners : List Nat) {b : Nat}
    (hb : b ∈ owners) (hold : neighbor edge rows pick b = true)
    (hnew : neighbor edge rest pick b = false) :
    capacity edge rest pick c owners + c b ≤ capacity edge rows pick c owners := by
  induction owners with
  | nil => simp at hb
  | cons a as ih =>
    rcases List.mem_cons.mp hb with he | ht
    · subst a
      have htail := cap_mono (edge:=edge) hsub pick c as
      simp only [capacity,sumBy,hold,hnew,ite_true,Bool.false_eq_true,ite_false,Nat.zero_add] at *
      omega
    · have htail := ih ht
      have hh := fun h => neighbor_subset (edge:=edge) hsub pick (b:=a) h
      simp only [capacity,sumBy] at htail ⊢
      cases h₁ : neighbor edge rest pick a <;>
        cases h₂ : neighbor edge rows pick a <;>
        simp [h₁,h₂] at hh ⊢ <;> omega

theorem no_neighbor_after {edge : Row → Nat → Bool} (rows : List Row)
    (pick : Row → Bool) (b : Nat) :
    neighbor edge (rows.filter fun r => !edge r b) pick b = false := by
  apply List.any_eq_false.mpr
  intro r hr he
  have h := (List.mem_filter.mp hr).2
  have h' := (Bool.and_eq_true _ _ ▸ he).2
  simp [h'] at h

theorem no_neighbor_no_mass {edge : Row → Nat → Bool} (rows : List Row)
    (pick : Row → Bool) (w : Row → Nat) (b : Nat)
    (h : neighbor edge rows pick b = false) :
    mass w pick (rows.filter fun r => edge r b) = 0 := by
  rw [mass_filter_eq]
  have hz := List.any_eq_false.mp h
  clear h
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    have hh := hz r (by simp)
    have ht := ih (fun x hx => hz x (by simp [hx]))
    cases he : pick r && edge r b <;> simp [mass,he] at hh ⊢
    exact ht

theorem mass_true (rows : List Row) (w : Row → Nat) :
    mass w (fun _ => true) rows = rowSum w rows := by
  induction rows with
  | nil => rfl
  | cons r rs ih => simp [mass,rowSum,ih]

/-- Removing an owner with insufficient incident demand never lowers the
deficiency of ANY original row cut. No edge of a retained row is removed. -/
theorem cheap_owner_cut {edge : Row → Nat → Bool} (rows : List Row)
    (w : Row → Nat) (c : Nat → Nat) (owners : List Nat) (pick : Row → Bool)
    {b : Nat} (hb : b ∈ owners)
    (hcheap : rowSum w (rows.filter fun r => edge r b) ≤ c b) :
    deficit edge rows pick w c owners ≤
      deficit edge (rows.filter fun r => !edge r b) pick w c owners := by
  let rest := rows.filter fun r => !edge r b
  have hsub : ∀ r ∈ rest, r ∈ rows := fun r hr => (List.mem_filter.mp hr).1
  have hs := mass_split rows w pick (fun r => edge r b)
  have hle := mass_mono w pick (fun _ => true) (rows.filter fun r => edge r b)
    (by simp)
  rw [mass_true] at hle
  have hcap := cap_mono (edge:=edge) hsub pick c owners
  cases he : neighbor edge rows pick b
  · have hz := no_neighbor_no_mass rows pick w b he
    unfold deficit
    change mass w pick rows - capacity edge rows pick c owners ≤
      mass w pick rest - capacity edge rest pick c owners
    change mass w pick rows = mass w pick (rows.filter fun r => edge r b) +
      mass w pick rest at hs
    omega
  · have hsave := cap_drop_one hsub pick c owners hb he (no_neighbor_after rows pick b)
    unfold deficit
    change mass w pick rows - capacity edge rows pick c owners ≤
      mass w pick rest - capacity edge rest pick c owners
    change mass w pick rows = mass w pick (rows.filter fun r => edge r b) +
      mass w pick rest at hs
    omega

/-- A cut of a filtered graph is exactly a cut of the full graph with
the filter applied to its row selector. This is the reverse implication. -/
theorem cut_filter_eq (edge : Row → Nat → Bool) (rows : List Row)
    (w : Row → Nat) (c : Nat → Nat) (owners : List Nat) (pick f : Row → Bool) :
    deficit edge (rows.filter f) pick w c owners =
      deficit edge rows (fun r => pick r && f r) w c owners := by
  unfold deficit
  rw [mass_filter_eq,cap_filter_eq]

theorem cheap_owner_allCuts_iff (edge : Row → Nat → Bool) (rows : List Row)
    (w : Row → Nat) (c : Nat → Nat) (owners : List Nat) {b T : Nat}
    (hb : b ∈ owners) (hcheap : rowSum w (rows.filter fun r => edge r b) ≤ c b) :
    AllCuts edge rows w c owners T ↔
      AllCuts edge (rows.filter fun r => !edge r b) w c owners T := by
  constructor
  · intro h pick
    rw [cut_filter_eq]
    exact h _
  · intro h pick
    exact Nat.le_trans (cheap_owner_cut rows w c owners pick hb hcheap) (h pick)

#print axioms mass_split
#print axioms cut_filter_eq
#print axioms cheap_owner_cut
#print axioms cheap_owner_allCuts_iff
end Erdos460.OwnerDeficiencyCore

namespace Erdos460.OwnerDeficiencyCore
open Erdos460.Acquisition Erdos460.OwnerCuts Erdos460.PrimeReuseCore Erdos460.PrimeTicket

def incident (edge : Row → Nat → Bool) (rows : List Row) (q : Nat) :=
  rows.filter fun r => edge r q

def eraseIncident (edge : Row → Nat → Bool) (rows : List Row) (q : Nat) :=
  rows.filter fun r => !edge r q

/-- Interleave the two operations. Only prime steps spend the error
budget. Owner steps spend no cut deficit. All edges remain original. -/
inductive MixedPeel (E O : Row → Nat → Bool) (K : Nat)
    (w : Row → Nat) (c : Nat → Nat) (owners : List Nat) :
    List Row → List Nat → List Row → Prop
  | done (rows : List Row) : MixedPeel E O K w c owners rows [] rows
  | primeStep (rows : List Row) (q : Nat) (qs : List Nat) (rest : List Row)
      (hne : 0 < (incident E rows q).length)
      (hsmall : (incident E rows q).length ≤ K)
      (tail : MixedPeel E O K w c owners (eraseIncident E rows q) qs rest) :
      MixedPeel E O K w c owners rows (q::qs) rest
  | ownerStep (rows : List Row) (b : Nat) (qs : List Nat) (rest : List Row)
      (hb : b ∈ owners) (hne : 0 < (incident O rows b).length)
      (hcheap : rowSum w (incident O rows b) ≤ c b)
      (tail : MixedPeel E O K w c owners (eraseIncident O rows b) qs rest) :
      MixedPeel E O K w c owners rows qs rest

theorem erase_subset {edge : Row → Nat → Bool} {rows : List Row} {q : Nat}
    {r : Row} (hr : r ∈ eraseIncident edge rows q) : r ∈ rows :=
  (List.mem_filter.mp hr).1

theorem erase_avoids {edge : Row → Nat → Bool} {rows : List Row} {q : Nat}
    {r : Row} (hr : r ∈ eraseIncident edge rows q) : edge r q = false := by
  have hh := (List.mem_filter.mp hr).2
  cases he : edge r q <;> simp [he] at hh ⊢

theorem incident_witness {edge : Row → Nat → Bool} {rows : List Row} {q : Nat}
    (h : 0 < (incident edge rows q).length) :
    ∃ r ∈ rows, edge r q = true := by
  cases he : incident edge rows q with
  | nil => simp [he] at h
  | cons r rs =>
    have hr : r ∈ incident edge rows q := by rw [he]; simp
    exact ⟨r,(List.mem_filter.mp hr).1,(List.mem_filter.mp hr).2⟩

theorem erase_length_lt {edge : Row → Nat → Bool} {rows : List Row} {q : Nat}
    (h : 0 < (incident edge rows q).length) :
    (eraseIncident edge rows q).length < rows.length := by
  obtain ⟨r,hr,he⟩ := incident_witness h
  exact List.length_filter_lt_length_iff_exists.mpr ⟨r,hr,by simp [he]⟩

theorem mixed_subset {E O : Row → Nat → Bool} {K : Nat}
    {w : Row → Nat} {c : Nat → Nat} {owners qs : List Nat}
    {rows rest : List Row} (h : MixedPeel E O K w c owners rows qs rest) :
    ∀ r ∈ rest, r ∈ rows := by
  induction h with
  | done _ => exact fun _ hr => hr
  | primeStep _ _ _ _ _ _ _ ih => exact fun r hr => erase_subset (ih r hr)
  | ownerStep _ _ _ _ _ _ _ _ ih => exact fun r hr => erase_subset (ih r hr)

theorem mixed_used_incident {E O : Row → Nat → Bool} {K : Nat}
    {w : Row → Nat} {c : Nat → Nat} {owners qs : List Nat}
    {rows rest : List Row} (h : MixedPeel E O K w c owners rows qs rest) :
    ∀ q ∈ qs, ∃ r ∈ rows, E r q = true := by
  induction h with
  | done _ => simp
  | primeStep _ p _ _ hne _ _ ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact incident_witness hne
    · obtain ⟨r,hr,he⟩ := ih q hq
      exact ⟨r,erase_subset hr,he⟩
  | ownerStep _ _ _ _ _ _ _ _ ih =>
    intro q hq
    obtain ⟨r,hr,he⟩ := ih q hq
    exact ⟨r,erase_subset hr,he⟩

theorem mixed_nodup {E O : Row → Nat → Bool} {K : Nat}
    {w : Row → Nat} {c : Nat → Nat} {owners qs : List Nat}
    {rows rest : List Row} (h : MixedPeel E O K w c owners rows qs rest) :
    qs.Nodup := by
  induction h with
  | done _ => simp
  | primeStep _ q _ _ _ _ tail ih =>
    refine List.nodup_cons.mpr ⟨?_,ih⟩
    intro hq
    obtain ⟨r,hr,he⟩ := mixed_used_incident tail q hq
    rw [erase_avoids hr] at he
    contradiction
  | ownerStep _ _ _ _ _ _ _ _ ih => exact ih

def Terminal (E O : Row → Nat → Bool) (K : Nat)
    (w : Row → Nat) (c : Nat → Nat) (owners : List Nat) (rows : List Row) : Prop :=
  (∀ q, (incident E rows q).length = 0 ∨ K < (incident E rows q).length) ∧
  ∀ b ∈ owners, (incident O rows b).length = 0 ∨ c b < rowSum w (incident O rows b)

/-- Existence uses strict row deletion, even with cascades between the
two vertex types. There is no assumed stable assignment. -/
theorem mixed_terminal_exists (E O : Row → Nat → Bool) (K : Nat)
    (w : Row → Nat) (c : Nat → Nat) (owners : List Nat) (rows : List Row) :
    ∃ qs rest, MixedPeel E O K w c owners rows qs rest ∧
      Terminal E O K w c owners rest := by
  classical
  have go : ∀ m : Nat, ∀ rs : List Row, rs.length = m →
      ∃ qs rest, MixedPeel E O K w c owners rs qs rest ∧
        Terminal E O K w c owners rest := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro rs hlen
      by_cases hp : ∃ q, 0 < (incident E rs q).length ∧ (incident E rs q).length ≤ K
      · obtain ⟨q,hne,hs⟩ := hp
        have hlt := erase_length_lt hne
        rw [hlen] at hlt
        obtain ⟨qs,rest,ht,hcore⟩ := ih _ hlt _ rfl
        exact ⟨q::qs,rest,MixedPeel.primeStep rs q qs rest hne hs ht,hcore⟩
      · by_cases ho : ∃ b ∈ owners, 0 < (incident O rs b).length ∧
            rowSum w (incident O rs b) ≤ c b
        · obtain ⟨b,hb,hne,hs⟩ := ho
          have hlt := erase_length_lt hne
          rw [hlen] at hlt
          obtain ⟨qs,rest,ht,hcore⟩ := ih _ hlt _ rfl
          exact ⟨qs,rest,MixedPeel.ownerStep rs b qs rest hb hne hs ht,hcore⟩
        · refine ⟨[],rs,MixedPeel.done rs,?_⟩
          constructor
          · intro q
            by_cases hz : (incident E rs q).length = 0
            · exact Or.inl hz
            · right
              by_cases hh : (incident E rs q).length ≤ K
              · exact False.elim (hp ⟨q,by omega,hh⟩)
              · omega
          · intro b hb
            by_cases hz : (incident O rs b).length = 0
            · exact Or.inl hz
            · right
              by_cases hh : rowSum w (incident O rs b) ≤ c b
              · exact False.elim (ho ⟨b,hb,by omega,hh⟩)
              · omega
  exact go rows.length rows rfl

theorem mass_incident_le (w : Row → Nat) (pick : Row → Bool)
    (edge : Row → Nat → Bool) (rows : List Row) (q : Nat) :
    mass w pick (incident edge rows q) ≤ rowSum w (incident edge rows q) := by
  rw [← mass_true]
  exact mass_mono w pick (fun _ => true) _ (by simp)

/-- Charge only low-degree PRIME batches, even if low-capacity OWNER
deletions occur between them. The loss bound is simultaneous in all cuts. -/
theorem mixed_scaled_cut {n Z R D K : Nat} {tau : Nat → Nat}
    {E O : Row → Nat → Bool} {w : Row → Nat} {c : Nat → Nat}
    {owners qs : List Nat} {rows rest : List Row}
    (h : MixedPeel E O K w c owners rows qs rest)
    (hR : 0 < R) (hz : R ≤ Z)
    (hw : ∀ r ∈ rows, r.1 ≤ n ∧ r.1*w r ≤ D*r.1.log2)
    (he : ∀ r ∈ rows, ∀ q, E r q = true → Legal n Z R tau r q)
    (pick : Row → Bool) :
    n*R*deficit O rows pick w c owners ≤
      n*R*deficit O rest pick w c owners +
        8*D*K*sumBy (fun q => (n/q)*q.log2) qs := by
  revert hw he
  induction h with
  | done rows =>
    intro _ _
    simp [sumBy]
  | primeStep rows q qs rest hne hs tail ih =>
    intro hw he
    obtain ⟨r,hr,hedge⟩ := incident_witness hne
    have hq := (he r hr q hedge).1
    have hbatch := legal_batch_bound hR hz hq (incident E rows q) w hs (by
      intro a ha
      obtain ⟨ha',hea⟩ := List.mem_filter.mp ha
      exact ⟨he a ha' q hea,hw a ha'⟩)
    have htail := ih (fun r hr => hw r (erase_subset hr))
      (fun r hr q hed => he r (erase_subset hr) q hed)
    have hsplit := mass_split rows w pick (fun r => E r q)
    have hm := mass_incident_le w pick E rows q
    have hcap := cap_mono (edge:=O) (rest:=eraseIncident E rows q)
      (fun r hr => erase_subset hr) pick c owners
    have hlocal : deficit O rows pick w c owners ≤
        deficit O (eraseIncident E rows q) pick w c owners +
        rowSum w (incident E rows q) := by
      unfold deficit
      change mass w pick rows = mass w pick (incident E rows q) +
        mass w pick (eraseIncident E rows q) at hsplit
      omega
    have hmul := Nat.mul_le_mul_left (n*R) hlocal
    rw [Nat.mul_add] at hmul
    rw [sumBy,Nat.mul_add]
    omega
  | ownerStep rows b qs rest hb _ hcheap tail ih =>
    intro hw he
    have hlocal := cheap_owner_cut rows w c owners pick hb hcheap
    have hmul := Nat.mul_le_mul_left (n*R) hlocal
    have htail := ih (fun r hr => hw r (erase_subset hr))
      (fun r hr q hed => he r (erase_subset hr) q hed)
    exact Nat.le_trans hmul htail

theorem mixed_global_cut {n Z R D K : Nat} {tau : Nat → Nat}
    {E O : Row → Nat → Bool} {w : Row → Nat} {c : Nat → Nat}
    {owners qs : List Nat} {rows rest : List Row}
    (h : MixedPeel E O K w c owners rows qs rest)
    (hn : 0 < n) (hR : 0 < R) (hz : R ≤ Z)
    (hw : ∀ r ∈ rows, r.1 ≤ n ∧ r.1*w r ≤ D*r.1.log2)
    (he : ∀ r ∈ rows, ∀ q, E r q = true → Legal n Z R tau r q)
    (pick : Row → Bool) :
    R*deficit O rows pick w c owners ≤
      R*deficit O rest pick w c owners + 8*D*K*n.log2 := by
  have htrace := mixed_scaled_cut h hR hz hw he pick
  have hp : ∀ q ∈ qs, Prime q := by
    intro q hq
    obtain ⟨r,hr,hedge⟩ := mixed_used_incident h q hq
    exact (he r hr q hedge).1
  have hsum := all_multiples qs hp (mixed_nodup h) n
  apply Nat.le_of_mul_le_mul_left _ hn
  calc
    n*(R*deficit O rows pick w c owners) = n*R*deficit O rows pick w c owners := by ac_rfl
    _ ≤ n*R*deficit O rest pick w c owners +
        8*D*K*sumBy (fun q => (n/q)*q.log2) qs := htrace
    _ ≤ n*R*deficit O rest pick w c owners + 8*D*K*(n*n.log2) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ hsum) _
    _ = n*(R*deficit O rest pick w c owners + 8*D*K*n.log2) := by
      rw [Nat.mul_add]
      congr 1 <;> ac_rfl

#print axioms mixed_subset
#print axioms mixed_used_incident
#print axioms mixed_nodup
#print axioms mixed_terminal_exists
#print axioms mixed_scaled_cut
#print axioms mixed_global_cut
end Erdos460.OwnerDeficiencyCore

namespace Erdos460.OwnerDeficiencyCore
open Erdos460.Acquisition Erdos460.SeedRetirement Erdos460.OwnerCuts Erdos460.PrimeReuseCore

noncomputable def primeEdge (n Z R : Nat) (tau : Nat → Nat) (r : Row) (q : Nat) : Bool :=
  open Classical in decide (Legal n Z R tau r q)

noncomputable def ownerEdge (n Z R : Nat) (tau : Nat → Nat) (r : Row) (b : Nat) : Bool :=
  open Classical in decide (∃ q, Legal n Z R tau r q ∧ tau q=b)

theorem primeEdge_iff {n Z R : Nat} {tau : Nat → Nat} {r : Row} {q : Nat} :
    primeEdge n Z R tau r q = true ↔ Legal n Z R tau r q := by
  classical
  simp [primeEdge]

theorem ownerEdge_iff {n Z R : Nat} {tau : Nat → Nat} {r : Row} {b : Nat} :
    ownerEdge n Z R tau r b = true ↔ ∃ q, Legal n Z R tau r q ∧ tau q=b := by
  classical
  simp [ownerEdge]

noncomputable def actualOwners (n : Nat) (tau : Nat → Nat) : List Nat :=
  open Classical in
  (List.range n).filter fun b => decide (0<b ∧ Fresh n tau b)

theorem actualOwners_nodup (n : Nat) (tau : Nat → Nat) :
    (actualOwners n tau).Nodup := by
  unfold actualOwners
  exact List.Pairwise.filter _ List.nodup_range

theorem actualOwners_iff {n : Nat} {tau : Nat → Nat} {b : Nat} :
    b ∈ actualOwners n tau ↔ 0<b ∧ Fresh n tau b := by
  classical
  simp only [actualOwners,List.mem_filter,List.mem_range,decide_eq_true_eq]
  constructor
  · exact And.right
  · intro h
    exact ⟨h.2.1,h⟩

theorem legal_owner_in_inventory {n Z R : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) {r : Row} {q : Nat}
    (hd : hit n r.1 r.2<n) (hl : Legal n Z R tau r q) :
    tau q ∈ actualOwners n tau := by
  have ht : tau q<n := by have := hl.2.2.2.2.2.1; omega
  have hf := ((ledger_to_schedule h).owns q hl.1 _ ht).mp rfl
  exact actualOwners_iff.mpr ⟨hl.2.2.2.2.1,hf.1⟩

theorem edge_incident_pos {E : Row → Nat → Bool} {rows : List Row}
    {r : Row} {q : Nat} (hr : r∈rows) (he : E r q=true) :
    0<(incident E rows q).length := by
  have hm : r ∈ incident E rows q := List.mem_filter.mpr ⟨hr,he⟩
  by_cases hz : (incident E rows q).length=0
  · rw [List.length_eq_zero_iff.mp hz] at hm
    simp at hm
  · omega

theorem cap_total (O : Row → Nat → Bool) (rows : List Row)
    (pick : Row → Bool) (c : Nat → Nat) (owners : List Nat) :
    capacity O rows pick c owners ≤ sumBy c owners := by
  unfold capacity
  induction owners with
  | nil => simp [sumBy]
  | cons b bs ih =>
    cases hh : neighbor O rows pick b <;> simp [sumBy,hh] <;> omega

/-- The residual contains a simultaneous core of HIGH prime reuse and
HIGH owner load. The same residual works for every original cut; no
edge is discarded or redirected, even at co-owned prime labels. -/
theorem actual_mixed_core {n Z R D K : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hn : 0<n) (hR : 0<R) (hz : R≤Z)
    (w : Row → Nat) (c : Nat → Nat) (rows : List Row)
    (hw : ∀ r∈rows, r.1≤n ∧ r.1*w r≤D*r.1.log2)
    (hstrict : ∀ r∈rows, hit n r.1 r.2<n) :
    ∃ qs rest,
      MixedPeel (primeEdge n Z R tau) (ownerEdge n Z R tau)
        K w c (actualOwners n tau) rows qs rest ∧ qs.Nodup ∧
      (∀ r∈rest, r∈rows) ∧
      (∀ r∈rest, ∀ q, Legal n Z R tau r q →
        K < (incident (primeEdge n Z R tau) rest q).length ∧
        c (tau q) < rowSum w (incident (ownerEdge n Z R tau) rest (tau q))) ∧
      (∀ pick, R*deficit (ownerEdge n Z R tau) rows pick w c (actualOwners n tau) ≤
        R*deficit (ownerEdge n Z R tau) rest pick w c (actualOwners n tau) +
        8*D*K*n.log2) ∧
      R*rowSum w rows ≤ R*rowSum w rest + 8*D*K*n.log2 +
        R*sumBy c (actualOwners n tau) := by
  let E := primeEdge n Z R tau
  let O := ownerEdge n Z R tau
  let os := actualOwners n tau
  obtain ⟨qs,rest,ht,hterm⟩ := mixed_terminal_exists E O K w c os rows
  have hsub := mixed_subset ht
  have hcut (pick : Row → Bool) :=
    mixed_global_cut ht hn hR hz hw (fun _ _ _ he => primeEdge_iff.mp he) pick
  refine ⟨qs,rest,ht,mixed_nodup ht,hsub,?_,hcut,?_⟩
  · intro r hr q hq
    have hp := edge_incident_pos hr (primeEdge_iff.mpr hq)
    have ho := edge_incident_pos hr (ownerEdge_iff.mpr ⟨q,hq,rfl⟩)
    have howner := legal_owner_in_inventory h (hstrict r (hsub r hr)) hq
    rcases hterm.1 q with hzero|hbig
    · change 0<(incident E rest q).length at hp
      omega
    · refine ⟨hbig,?_⟩
      rcases hterm.2 (tau q) howner with hzero|hbig'
      · change 0<(incident O rest (tau q)).length at ho
        omega
      · exact hbig'
  · have hfull := hcut (fun _ => true)
    have hcap := cap_total O rows (fun _ => true) c os
    have hmass : rowSum w rows ≤ deficit O rows (fun _ => true) w c os + sumBy c os := by
      unfold deficit
      rw [mass_true]
      omega
    have hrest : deficit O rest (fun _ => true) w c os ≤ rowSum w rest := by
      unfold deficit
      rw [mass_true]
      omega
    have h1 := Nat.mul_le_mul_left R hmass
    have h2 := Nat.mul_le_mul_left R hrest
    rw [Nat.mul_add] at h1
    change R*rowSum w rows ≤ R*rowSum w rest + 8*D*K*n.log2 + R*sumBy c os
    omega

#print axioms primeEdge_iff
#print axioms ownerEdge_iff
#print axioms actualOwners_nodup
#print axioms legal_owner_in_inventory
#print axioms actual_mixed_core
end Erdos460.OwnerDeficiencyCore

namespace Erdos460.OwnerDeficiencyCore
open Erdos460.OwnerCuts Erdos460.PrimeReuseCore

theorem rowSum_sublist (w : Row → Nat) {xs ys : List Row}
    (h : xs.Sublist ys) : rowSum w xs ≤ rowSum w ys := by
  induction h with
  | slnil => simp [rowSum]
  | cons _ _ ih => simp only [rowSum]; omega
  | cons_cons _ _ ih => simp only [rowSum]; omega

theorem mixed_sublist {E O : Row → Nat → Bool} {K : Nat}
    {w : Row → Nat} {c : Nat → Nat} {owners qs : List Nat}
    {rows rest : List Row} (h : MixedPeel E O K w c owners rows qs rest) :
    rest.Sublist rows := by
  induction h with
  | done _ => exact List.Sublist.refl _
  | primeStep _ _ _ _ _ _ _ ih => exact ih.trans List.filter_sublist
  | ownerStep _ _ _ _ _ _ _ _ ih => exact ih.trans List.filter_sublist

/-- A terminal sublist survives every permitted deletion order. -/
theorem terminal_survives {E O : Row → Nat → Bool} {K : Nat}
    {w : Row → Nat} {c : Nat → Nat} {owners qs : List Nat}
    {rows rest xs : List Row} (h : MixedPeel E O K w c owners rows qs rest)
    (hs : xs.Sublist rows) (hc : Terminal E O K w c owners xs) :
    xs.Sublist rest := by
  induction h with
  | done _ => exact hs
  | primeStep rows q qs rest _ hsmall tail ih =>
    have hsub : (incident E xs q).Sublist (incident E rows q) :=
      hs.filter _
    have hz : (incident E xs q).length = 0 := by
      rcases hc.1 q with hh|hh
      · exact hh
      · have hle := hsub.length_le
        omega
    have he : eraseIncident E xs q = xs := by
      apply List.filter_eq_self.mpr
      intro r hr
      cases hE : E r q
      · simp
      · have hp := edge_incident_pos hr hE
        omega
    have hnext : xs.Sublist (eraseIncident E rows q) := by
      have hh := hs.filter (fun r => !E r q)
      change (eraseIncident E xs q).Sublist (eraseIncident E rows q) at hh
      rwa [he] at hh
    exact ih hnext
  | ownerStep rows b qs rest hb _ hcheap tail ih =>
    have hsub : (incident O xs b).Sublist (incident O rows b) :=
      hs.filter _
    have hz : (incident O xs b).length = 0 := by
      rcases hc.2 b hb with hh|hh
      · exact hh
      · have hle := rowSum_sublist w hsub
        omega
    have he : eraseIncident O xs b = xs := by
      apply List.filter_eq_self.mpr
      intro r hr
      cases hO : O r b
      · simp
      · have hp := edge_incident_pos hr hO
        omega
    have hnext : xs.Sublist (eraseIncident O rows b) := by
      have hh := hs.filter (fun r => !O r b)
      change (eraseIncident O xs b).Sublist (eraseIncident O rows b) at hh
      rwa [he] at hh
    exact ih hnext

/-- No dependence on the order in which the two deletion types fire. -/
theorem terminal_unique {E O : Row → Nat → Bool} {K : Nat}
    {w : Row → Nat} {c : Nat → Nat} {owners qs ps : List Nat}
    {rows rest other : List Row}
    (h : MixedPeel E O K w c owners rows qs rest)
    (h' : MixedPeel E O K w c owners rows ps other)
    (hc : Terminal E O K w c owners rest)
    (hc' : Terminal E O K w c owners other) : rest=other := by
  have h1 := terminal_survives h' (mixed_sublist h) hc
  have h2 := terminal_survives h (mixed_sublist h') hc'
  have hl := h1.length_le
  have hl' := h2.length_le
  exact h1.eq_of_length (by omega)

#print axioms rowSum_sublist
#print axioms mixed_sublist
#print axioms terminal_survives
#print axioms terminal_unique
end Erdos460.OwnerDeficiencyCore
