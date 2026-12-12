import PrimeTicket

set_option autoImplicit false

namespace Erdos460.PrimeReuseCore
open Erdos460.Acquisition Erdos460.SeedRetirement Erdos460.OwnerCuts
open Erdos460.PrimeTicket

def rowSum (w : Row → Nat) : List Row → Nat
  | [] => 0
  | r :: rs => w r + rowSum w rs

/-- An ordered legal-label deletion trace. Every step removes the ENTIRE
current incidence neighborhood. Different prime labels may share owners. -/
inductive Peel (edge : Row → Nat → Bool) (K : Nat) :
    List Row → List Nat → List Row → Prop
  | done (rows : List Row) : Peel edge K rows [] rows
  | step (rows : List Row) (q : Nat) (qs : List Nat) (rest : List Row)
      (small : (rows.filter (fun r => edge r q)).length ≤ K)
      (tail : Peel edge K (rows.filter (fun r => !edge r q)) qs rest) :
      Peel edge K rows (q :: qs) rest

theorem rowSum_split (w : Row → Nat) (f : Row → Bool) (rows : List Row) :
    rowSum w rows = rowSum w (rows.filter f) +
      rowSum w (rows.filter (fun r => !f r)) := by
  induction rows with
  | nil => simp [rowSum]
  | cons r rs ih =>
    cases h : f r <;> simp [List.filter, h, rowSum] at ih ⊢ <;> omega

theorem peel_subset {edge : Row → Nat → Bool} {K : Nat}
    {rows : List Row} {qs : List Nat} {rest : List Row}
    (h : Peel edge K rows qs rest) : ∀ r ∈ rest, r ∈ rows := by
  induction h with
  | done rows => exact fun _ hr => hr
  | step rows q qs rest _ _ ih =>
    intro r hr
    exact (List.mem_filter.mp (ih r hr)).1

/-- Deleted labels have no surviving incidence, including after cascades. -/
theorem peel_avoids {edge : Row → Nat → Bool} {K : Nat}
    {rows : List Row} {qs : List Nat} {rest : List Row}
    (h : Peel edge K rows qs rest) :
    ∀ q ∈ qs, ∀ r ∈ rest, edge r q = false := by
  induction h with
  | done rows => simp
  | step rows p ps rest _ ht ih =>
    intro q hq r hr
    rcases List.mem_cons.mp hq with rfl | hq
    · have hh := (List.mem_filter.mp (peel_subset ht r hr)).2
      cases he : edge r q <;> simp [he] at hh ⊢
    · exact ih q hq r hr

/-- At most K tickets of ONE prime over the entire row inventory.
No owner-count or owner-injectivity premise occurs. -/
theorem legal_batch_bound {n Z R D K q : Nat} {tau : Nat → Nat}
    (hR : 0 < R) (hz : R ≤ Z) (hq : Prime q)
    (rows : List Row) (w : Row → Nat) (hlen : rows.length ≤ K)
    (hrows : ∀ r ∈ rows, Legal n Z R tau r q ∧
      r.1 ≤ n ∧ r.1 * w r ≤ D * r.1.log2) :
    n * R * rowSum w rows ≤ 8 * D * K * ((n / q) * q.log2) := by
  have aux (rs : List Row) (hsub : ∀ r ∈ rs, r ∈ rows) :
      n * R * rowSum w rs ≤
        (8 * D * ((n / q) * q.log2)) * rs.length := by
    induction rs with
    | nil => simp [rowSum]
    | cons r rs ih =>
      obtain ⟨⟨_,_,_,hlarge,_,_,hsep⟩,hpn,hw⟩ :=
        hrows r (hsub r (by simp))
      have hqn : q ≤ n := by
        have hh := Nat.mul_le_mul_right q hR
        rw [Nat.one_mul] at hh
        omega
      have ht := ticket_floor hq.1 hR (by omega) hsep hqn hw
      have hi := ih (fun x hx => hsub x (by simp [hx]))
      simp only [rowSum, List.length_cons, Nat.mul_add, Nat.mul_succ]
      omega
  calc
    n * R * rowSum w rows ≤
        (8 * D * ((n / q) * q.log2)) * rows.length := aux rows (fun _ h => h)
    _ ≤ (8 * D * ((n / q) * q.log2)) * K :=
      Nat.mul_le_mul_left _ hlen
    _ = 8 * D * K * ((n / q) * q.log2) := by ac_rfl

/-- Weighted deletion bound before evaluating the distinct-prime sum. -/
theorem peel_prime_budget {n Z R D K : Nat} {tau : Nat → Nat}
    {edge : Row → Nat → Bool} (hR : 0 < R) (hz : R ≤ Z)
    (w : Row → Nat) {rows : List Row} {qs : List Nat} {rest : List Row}
    (ht : Peel edge K rows qs rest)
    (hp : ∀ q ∈ qs, Prime q)
    (hw : ∀ r ∈ rows, r.1 ≤ n ∧ r.1 * w r ≤ D * r.1.log2)
    (he : ∀ r ∈ rows, ∀ q ∈ qs, edge r q = true → Legal n Z R tau r q) :
    n * R * rowSum w rows ≤ n * R * rowSum w rest +
      8 * D * K * sumBy (fun q => (n / q) * q.log2) qs := by
  revert hp hw he
  induction ht with
  | done rows => intro _ _ _; simp [sumBy]
  | step rows q qs rest hsize htail ih =>
    intro hp hw he
    have hpq := hp q (by simp)
    have hb := legal_batch_bound hR hz hpq
      (rows.filter (fun r => edge r q)) w hsize (by
        intro r hr
        obtain ⟨hr,hedge⟩ := List.mem_filter.mp hr
        exact ⟨he r hr q (by simp) hedge, hw r hr⟩)
    have hi := ih
      (fun p hp' => hp p (by simp [hp']))
      (fun r hr => hw r (List.mem_filter.mp hr).1)
      (fun r hr p hp' h => he r (List.mem_filter.mp hr).1 p (by simp [hp']) h)
    have hs := rowSum_split w (fun r => edge r q) rows
    rw [hs, Nat.mul_add, sumBy, Nat.mul_add]
    omega

/-- Global loss for any legal-label trace at one endpoint, all blocks
together. At most K rows are deleted per distinct prime, with no condition
that these prime labels have distinct actual owners. -/
theorem peel_weight_bound {n Z R D K : Nat} {tau : Nat → Nat}
    {edge : Row → Nat → Bool} (hn : 0 < n) (hR : 0 < R) (hz : R ≤ Z)
    (w : Row → Nat) {rows : List Row} {qs : List Nat} {rest : List Row}
    (ht : Peel edge K rows qs rest) (hnd : qs.Nodup)
    (hp : ∀ q ∈ qs, Prime q)
    (hw : ∀ r ∈ rows, r.1 ≤ n ∧ r.1 * w r ≤ D * r.1.log2)
    (he : ∀ r ∈ rows, ∀ q ∈ qs, edge r q = true → Legal n Z R tau r q) :
    R * rowSum w rows ≤ R * rowSum w rest + 8 * D * K * n.log2 := by
  have htrace := peel_prime_budget hR hz w ht hp hw he
  have hprime := all_multiples qs hp hnd n
  apply Nat.le_of_mul_le_mul_left _ hn
  calc
    n * (R * rowSum w rows) = n * R * rowSum w rows := by ac_rfl
    _ ≤ n * R * rowSum w rest +
        8 * D * K * sumBy (fun q => (n / q) * q.log2) qs := htrace
    _ ≤ n * R * rowSum w rest + 8 * D * K * (n * n.log2) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ hprime) _
    _ = n * (R * rowSum w rest + 8 * D * K * n.log2) := by
      rw [Nat.mul_add]
      congr 1 <;> ac_rfl

theorem zero_degree_keeps_mass {edge : Row → Nat → Bool}
    {rows : List Row} {qs : List Nat} {rest : List Row}
    (ht : Peel edge 0 rows qs rest) (w : Row → Nat) :
    rowSum w rows = rowSum w rest := by
  induction ht with
  | done rows => rfl
  | step rows q qs rest hs _ ih =>
    have hz : rows.filter (fun r => edge r q) = [] :=
      List.length_eq_zero_iff.mp (by omega)
    have hh := rowSum_split w (fun r => edge r q) rows
    rw [hz] at hh
    simp only [rowSum, Nat.zero_add] at hh
    exact hh.trans ih

#print axioms rowSum_split
#print axioms peel_subset
#print axioms peel_avoids
#print axioms legal_batch_bound
#print axioms peel_prime_budget
#print axioms peel_weight_bound
#print axioms zero_degree_keeps_mass

/-- Exact legality is tested on the original graph. A surviving row
cannot have a legal label that was processed, even if another surviving
label has the same owner. No owner is removed from the tariff inventory. -/
theorem surviving_legal_not_peeled {n Z R K : Nat} {tau : Nat → Nat}
    {edge : Row → Nat → Bool} {rows : List Row}
    {qs : List Nat} {rest : List Row}
    (ht : Peel edge K rows qs rest)
    (hcomplete : ∀ r ∈ rows, ∀ q, edge r q = true ↔ Legal n Z R tau r q)
    {r : Row} (hr : r ∈ rest) {q : Nat} (hq : Legal n Z R tau r q) :
    q ∉ qs := by
  intro hin
  have hfalse := peel_avoids ht q hin r hr
  have htrue := (hcomplete r (peel_subset ht r hr) q).mpr hq
  rw [hfalse] at htrue
  contradiction

theorem rowSum_mask (w : Row → Nat) (f : Row → Bool) (rows : List Row) :
    rowSum (fun r => if f r then w r else 0) rows = mass w f rows := by
  induction rows with
  | nil => rfl
  | cons r rs ih => simp only [rowSum, mass, ih]

/-- Transfer any fixed cut selector from the original row set to the
retained row set. The selector is not recomputed after deleting labels.
For actual complete-neighborhood cuts, use the SAME Legal predicate and
owner inventory. The allowed capacity decrease is explicit. -/
theorem peel_cut_transfer {n Z R D K cOriginal cCore : Nat}
    {tau : Nat → Nat} {edge : Row → Nat → Bool}
    (hn : 0 < n) (hR : 0 < R) (hz : R ≤ Z)
    (w : Row → Nat) (f : Row → Bool)
    {rows : List Row} {qs : List Nat} {rest : List Row}
    (ht : Peel edge K rows qs rest) (hnd : qs.Nodup)
    (hp : ∀ q ∈ qs, Prime q)
    (hw : ∀ r ∈ rows, r.1 ≤ n ∧ r.1 * w r ≤ D * r.1.log2)
    (he : ∀ r ∈ rows, ∀ q ∈ qs,
      edge r q = true → Legal n Z R tau r q)
    (hcap : cCore ≤ cOriginal) :
    R * (mass w f rows - cOriginal) ≤
      R * (mass w f rest - cCore) + 8 * D * K * n.log2 := by
  let masked : Row → Nat := fun r => if f r then w r else 0
  have hmasked : ∀ r ∈ rows,
      r.1 ≤ n ∧ r.1 * masked r ≤ D * r.1.log2 := by
    intro r hr
    have hh := hw r hr
    refine ⟨hh.1, ?_⟩
    cases hf : f r <;> simp [masked, hf] <;> exact hh.2
  have hb := peel_weight_bound hn hR hz masked ht hnd hp hmasked he
  have hleft := rowSum_mask w f rows
  have hright := rowSum_mask w f rest
  change rowSum masked rows = mass w f rows at hleft
  change rowSum masked rest = mass w f rest at hright
  rw [hleft, hright] at hb
  have hc := Nat.mul_le_mul_left R hcap
  rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
  omega

#print axioms surviving_legal_not_peeled
#print axioms rowSum_mask
#print axioms peel_cut_transfer

/-- Finite maximal peeling exists. The induction removes one prime from
the finite inventory; no termination or density premise is assumed. -/
theorem maximal_peel_exists (edge : Row → Nat → Bool) (K : Nat)
    (rows : List Row) (labels : List Nat) (hlabels : labels.Nodup) :
    ∃ used rest, Peel edge K rows used rest ∧ used.Nodup ∧
      (∀ q ∈ used, q ∈ labels) ∧
      ∀ q ∈ labels, (rest.filter (fun r => edge r q)).length = 0 ∨
        K < (rest.filter (fun r => edge r q)).length := by
  classical
  have solve : ∀ m : Nat, ∀ pool : List Nat, pool.length = m → pool.Nodup →
      ∀ rs : List Row, ∃ used rest, Peel edge K rs used rest ∧ used.Nodup ∧
        (∀ q ∈ used, q ∈ pool) ∧
        ∀ q ∈ pool, (rest.filter (fun r => edge r q)).length = 0 ∨
          K < (rest.filter (fun r => edge r q)).length := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro pool hlen hnd rs
      by_cases hx : ∃ q ∈ pool,
          0 < (rs.filter (fun r => edge r q)).length ∧
          (rs.filter (fun r => edge r q)).length ≤ K
      · obtain ⟨q,hq,_,hsmall⟩ := hx
        let next := pool.filter (fun p => decide (p ≠ q))
        have hlt : next.length < m := by
          rw [← hlen]
          exact List.length_filter_lt_length_iff_exists.mpr ⟨q,hq,by simp⟩
        have hnext : next.Nodup := List.Pairwise.filter _ hnd
        obtain ⟨used,rest,ht,hused,hsub,hcore⟩ :=
          ih next.length hlt next rfl hnext (rs.filter (fun r => !edge r q))
        have hfull : Peel edge K rs (q :: used) rest :=
          Peel.step rs q used rest hsmall ht
        have hnot : q ∉ used := by
          intro hu
          have hh := (List.mem_filter.mp (hsub q hu)).2
          exact (of_decide_eq_true hh) rfl
        refine ⟨q :: used,rest,hfull,List.nodup_cons.mpr ⟨hnot,hused⟩,?_,?_⟩
        · intro p hp
          rcases List.mem_cons.mp hp with he | hp
          · exact he.symm ▸ hq
          · exact (List.mem_filter.mp (hsub p hp)).1
        · intro p hp
          by_cases he : p = q
          · left
            apply List.length_eq_zero_iff.mpr
            apply List.filter_eq_nil_iff.mpr
            intro r hr
            rw [he]
            have hz := peel_avoids hfull q (by simp) r hr
            simp [hz]
          · exact hcore p (List.mem_filter.mpr ⟨hp,decide_eq_true he⟩)
      · refine ⟨[],rs,Peel.done rs,by simp,?_,?_⟩
        · simp
        · intro q hq
          by_cases hz : (rs.filter (fun r => edge r q)).length = 0
          · exact Or.inl hz
          · right
            have hnot : ¬ (rs.filter (fun r => edge r q)).length ≤ K := by
              intro hh
              exact hx ⟨q,hq,by omega,hh⟩
            omega
  exact solve labels.length labels rfl hlabels rows

/-- Complete actual Legal inventory gives an existing terminal core and
its loss bound. Every remaining legal edge is the original edge, and
co-owned primes are permitted. No analytic supply premise enters. -/
theorem exists_legal_reuse_core {n Z R D K : Nat} {tau : Nat → Nat}
    {edge : Row → Nat → Bool} (hn : 0 < n) (hR : 0 < R) (hz : R ≤ Z)
    (w : Row → Nat) (rows : List Row) (labels : List Nat)
    (hlabels : labels.Nodup) (hp : ∀ q ∈ labels, Prime q)
    (hw : ∀ r ∈ rows, r.1 ≤ n ∧ r.1 * w r ≤ D * r.1.log2)
    (hedge : ∀ r ∈ rows, ∀ q, edge r q = true ↔ Legal n Z R tau r q)
    (hinventory : ∀ r ∈ rows, ∀ q, Legal n Z R tau r q → q ∈ labels) :
    ∃ used rest, Peel edge K rows used rest ∧ used.Nodup ∧
      (∀ q ∈ used, q ∈ labels) ∧
      (∀ q, (rest.filter (fun r => edge r q)).length = 0 ∨
        K < (rest.filter (fun r => edge r q)).length) ∧
      R * rowSum w rows ≤ R * rowSum w rest + 8 * D * K * n.log2 := by
  obtain ⟨used,rest,ht,hnd,hsub,hcore⟩ := maximal_peel_exists edge K rows labels hlabels
  refine ⟨used,rest,ht,hnd,hsub,?_,?_⟩
  · intro q
    by_cases hq : q ∈ labels
    · exact hcore q hq
    · left
      apply List.length_eq_zero_iff.mpr
      apply List.filter_eq_nil_iff.mpr
      intro r hr
      have hmem := peel_subset ht r hr
      have hfalse : ¬ edge r q = true := by
        intro htrue
        exact hq (hinventory r hmem q ((hedge r hmem q).mp htrue))
      cases hh : edge r q <;> simp [hh] at hfalse ⊢
  · exact peel_weight_bound hn hR hz w ht hnd
      (fun q hq => hp q (hsub q hq)) hw
      (fun r hr q _ he => (hedge r hr q).mp he)

#print axioms maximal_peel_exists
#print axioms exists_legal_reuse_core

end Erdos460.PrimeReuseCore
