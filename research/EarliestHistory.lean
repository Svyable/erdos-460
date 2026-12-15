import DistinctPrimeRank

/-! Earliest-blocker two-sided paths for the strict anchored scan.
The dependency is pinned to the audited PR132, not an analytic premise. -/
namespace Erdos460.EarliestHistory
open Erdos460.Acquisition Erdos460.CausalPeeling Erdos460.DistinctPrimeRank

theorem least_witness (P : Nat → Prop) (a : Nat) (ha : P a) :
    ∃ b, b≤a ∧ P b ∧ ∀ c, c<b → ¬P c := by
  classical
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases h : ∃ c, c<a ∧ P c
    · obtain ⟨c,hc,hP⟩ := h
      obtain ⟨b,hb,hPb,hm⟩ := ih c hc hP
      exact ⟨b,by omega,hPb,hm⟩
    · exact ⟨a,Nat.le_refl _,ha,fun c hc hPc => h ⟨c,hc,hPc⟩⟩

/-- Every missed selected row has a rejected unresolved child. The
EARLIEST actual positive blocker of that child is also missed at
the previous round; all smaller selected marks are coprime to it. -/
theorem earliest_two_step {n k d : Nat} {S : Nat → Prop}
    (hg : Greedy n S) (hd : Pos S d) (hm : ¬lower n (k+1) d) :
    ∃ a r, Pos S a ∧ a<r ∧ r<d ∧ Candidate n r ∧
      ¬S r ∧ ¬lower n k a ∧
      ¬Nat.Coprime (n-d) (n-r) ∧ ¬Nat.Coprime (n-r) (n-a) ∧
      (∀ b, 0<b → b<a → S b → Nat.Coprime (n-r) (n-b)) := by
  have hu : Unknown n (k+1) d := ⟨(bracket hg (k+1)).2 d hd,hm⟩
  obtain ⟨r,hr,hrd,hur,hopp,hc⟩ := unresolved_predecessor hg hu
  have hrej : ¬S r := fun h => (hopp.mp h) hd.2
  have hrc := unknown_candidate hur
  let P : Nat → Prop := fun a => Pos S a ∧ a<r ∧ ¬Nat.Coprime (n-r) (n-a)
  have hex : ∃ a, P a := by
    by_cases h : ∃ a, P a
    · exact h
    · exfalso
      apply hrej
      apply (hg r).mpr
      refine ⟨hrc.2.1,?_⟩
      intro a har hsa
      by_cases hz : a=0
      · simpa [hz] using hrc.2.2
      · by_cases hcop : Nat.Coprime (n-r) (n-a)
        · exact hcop
        · exact False.elim (h ⟨a,⟨by omega,hsa⟩,har,hcop⟩)
  obtain ⟨b,hb⟩ := hex
  obtain ⟨a,_,ha,hmin⟩ := least_witness P b hb
  have hmiss : ¬lower n k a := by
    intro hL
    exact ha.2.2 (((upper_eq_step n k r).mp hur.1).2 a ha.1.1 ha.2.1 hL)
  refine ⟨a,r,ha.1,ha.2.1,hrd,hrc,hrej,hmiss,hc,ha.2.2,?_⟩
  intro c hc hca hsc
  by_cases hcop : Nat.Coprime (n-r) (n-c)
  · exact hcop
  · exact False.elim (hmin c hca ⟨⟨hc,hsc⟩,by have := ha.2.1; omega,hcop⟩)

/-- Each link stores both prime labels, the real chronological
earliest-blocker condition, and exact stride-dependent gaps. -/
structure Link (n : Nat) (S : Nat → Prop) (q stride : Nat) where
  a : Nat
  r : Nat
  d : Nat
  left : Nat
  right : Nat
  ha : Pos S a
  hd : Pos S d
  har : a<r
  hrd : r<d
  hrc : Candidate n r
  hrej : ¬S r
  hleft : Prime left
  hright : Prime right
  hL : q≤left
  hR : q≤right
  leftOwner : left∣n-a
  rightOwner : right∣n-d
  leftRow : left∣n-r
  rightRow : right∣n-r
  leftGap : stride*left≤r-a
  rightGap : stride*right≤d-r
  earliest : ∀ b, 0<b → b<a → S b → Nat.Coprime (n-r) (n-b)

/-- Reverse chronological list. Each rejected row is paid by the
earliest possible actual selected predecessor, not an arbitrary
feasible assignment of a prime. -/
inductive Chain (n : Nat) (S : Nat → Prop) (q stride : Nat) :
    Nat → List (Link n S q stride) → Prop where
  | nil {d} (hd : Pos S d) : Chain n S q stride d []
  | cons (x : Link n S q stride) {xs} :
      Chain n S q stride x.a xs → Chain n S q stride x.d (x::xs)

theorem chain_rows {n q stride d : Nat} {S : Nat → Prop}
    {xs : List (Link n S q stride)} (h : Chain n S q stride d xs) :
    ∀ x∈xs, x.d≤d ∧ x.a<d := by
  induction h with
  | nil => intro x hx; simp at hx
  | cons x ht ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hm
    · exact ⟨Nat.le_refl _,by have := y.har; have := y.hrd; omega⟩
    · obtain ⟨h1,h2⟩ := ih y hm
      have := x.har
      have := x.hrd
      omega

/-- Triangular exclusion: later rejected rows do NOT collide with
any earlier left owner of the same chain other than their own
earliest blocker. This is not a spacing or product condition. -/
theorem triangular_history {n q stride d : Nat} {S : Nat → Prop}
    {xs : List (Link n S q stride)} (h : Chain n S q stride d xs) :
    xs.Pairwise (fun x y => y.a<x.a ∧
      Nat.Coprime (n-x.r) (n-y.a)) := by
  induction h with
  | nil => exact List.Pairwise.nil
  | cons x ht ih =>
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih⟩
    intro y hy
    have hy' := (chain_rows ht y hy).2
    exact ⟨hy',x.earliest y.a y.ha.1 hy' y.ha.2⟩

theorem link_primes_ne {n q stride : Nat} {S : Nat → Prop}
    (hg : Greedy n S) (x : Link n S q stride) : x.left≠x.right := by
  intro he
  have hc := greedy_pairwise hg x.ha.2 x.hd.2 (by have := x.har; have := x.hrd; omega)
  exact Nat.not_coprime_of_dvd_of_dvd x.hleft.1 x.leftOwner (he ▸ x.rightOwner) hc

theorem chain_distinct_both {n q stride d : Nat} {S : Nat → Prop}
    (hg : Greedy n S) {xs : List (Link n S q stride)}
    (h : Chain n S q stride d xs) :
    (xs.map Link.left).Nodup ∧ (xs.map Link.right).Nodup := by
  induction h with
  | nil => simp
  | cons x ht ih =>
    constructor
    · apply List.nodup_cons.mpr
      refine ⟨?_,ih.1⟩
      intro hp
      obtain ⟨y,hy,he⟩ := List.mem_map.mp hp
      have hy' := (chain_rows ht y hy).2
      have hc := greedy_pairwise hg y.ha.2 x.ha.2 (by omega : y.a≠x.a)
      exact Nat.not_coprime_of_dvd_of_dvd y.hleft.1 y.leftOwner (he ▸ x.leftOwner) hc
    · apply List.nodup_cons.mpr
      refine ⟨?_,ih.2⟩
      intro hp
      obtain ⟨y,hy,he⟩ := List.mem_map.mp hp
      have hy' := (chain_rows ht y hy).1
      have ha := x.har
      have hd := x.hrd
      have hc := greedy_pairwise hg y.hd.2 x.hd.2 (by omega : y.d≠x.d)
      exact Nat.not_coprime_of_dvd_of_dvd y.hright.1 y.rightOwner (he ▸ x.rightOwner) hc

/-- A cross-column repeat can only join the very same actual owner.
Distinctness of the full concatenation is false. -/
theorem cross_repeat_owner {n q stride : Nat} {S : Nat → Prop}
    (hg : Greedy n S) (x y : Link n S q stride)
    (he : x.left=y.right) : x.a=y.d :=
  unique_owner hg x.hleft x.ha.2 y.hd.2 x.leftOwner (he ▸ y.rightOwner)

theorem chain_gap_budget {n q stride d : Nat} {S : Nat → Prop}
    {xs : List (Link n S q stride)} (h : Chain n S q stride d xs) :
    1+stride*(xs.map Link.left).sum+stride*(xs.map Link.right).sum≤d := by
  induction h with
  | nil hd =>
    have hp := hd.1
    simp
    omega
  | cons x ht ih =>
    have h1 := x.leftGap
    have h2 := x.rightGap
    have ha := x.har
    have hd := x.hrd
    simp only [List.map_cons,List.sum_cons,Nat.mul_add]
    omega

theorem odd_of_candidate_factor {n d p : Nat} (hn : 2∣n)
    (hd : Candidate n d) (hp : p∣n-d) : p%2=1 := by
  by_cases h : p%2=0
  · exact False.elim (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2)
      (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h) hp) hn hd.2.2)
  · omega

theorem earliest_chain {n q k d : Nat} {S : Nat → Prop}
    (hg : Greedy n S) (hn : 2∣n)
    (hw : ∀ p, Prime p → p<q → p∣n)
    (hd : Pos S d) (hm : ¬lower n k d) :
    ∃ xs : List (Link n S q 2), Chain n S q 2 d xs ∧ xs.length=k := by
  induction k generalizing d with
  | zero => exact ⟨[],Chain.nil hd,rfl⟩
  | succ k ih =>
    obtain ⟨a,r,ha,har,hrd,hrc,hrej,hmiss,hc,hca,hearly⟩ :=
      earliest_two_step hg hd hm
    have hac := ((step_fixed hg a).mpr ha).1
    have hdc := ((step_fixed hg d).mpr hd).1
    obtain ⟨p,hp,hpq,hpr,hpa,hpg⟩ := collision_gap hn hw hac hrc har hca
    obtain ⟨s,hs,hsq,hsd,hsr,hsg⟩ := collision_gap hn hw hrc hdc hrd hc
    obtain ⟨xs,hxs,hlen⟩ := ih ha hmiss
    let x : Link n S q 2 :=
      ⟨a,r,d,p,s,ha,hd,har,hrd,hrc,hrej,hp,hs,hpq,hsq,hpa,hsd,hpr,hsr,hpg,hsg,hearly⟩
    exact ⟨x::xs,Chain.cons x hxs,by simp [hlen]⟩

/-- Two distinct streams, not one: each consumes k different odd labels.
No assumption of distinctness between the streams is made. -/
theorem missed_two_sided_quadratic {n q k d : Nat} {S : Nat → Prop}
    (hg : Greedy n S) (hn : 2∣n)
    (hw : ∀ p, Prime p → p<q → p∣n)
    (hd : Pos S d) (hm : ¬lower n k d) :
    1+4*(q*k+k*(k-1))≤d := by
  obtain ⟨xs,hxs,hlen⟩ := earliest_chain hg hn hw hd hm
  have hnd := chain_distinct_both hg hxs
  have hl := odd_label_sum (xs.map Link.left) q hnd.1 (by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
    exact ⟨x.hL,odd_of_candidate_factor hn (((step_fixed hg x.a).mpr x.ha).1) x.leftOwner⟩)
  have hr := odd_label_sum (xs.map Link.right) q hnd.2 (by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
    exact ⟨x.hR,odd_of_candidate_factor hn (((step_fixed hg x.d).mpr x.hd).1) x.rightOwner⟩)
  simp only [List.length_map,hlen] at hl hr
  have h := chain_gap_budget hxs
  omega

theorem two_sided_prefix_exact {n q k d : Nat} {S : Nat → Prop}
    (hg : Greedy n S) (hn : 2∣n)
    (hw : ∀ p, Prime p → p<q → p∣n)
    (hd : d<1+4*(q*k+k*(k-1))) :
    (lower n k d ↔ Pos S d) ∧ (upper n k d ↔ Pos S d) := by
  have hL : ∀ a, a<1+4*(q*k+k*(k-1)) → Pos S a → lower n k a := by
    intro a ha hs
    by_cases h : lower n k a
    · exact h
    · have hh := missed_two_sided_quadratic hg hn hw hs h
      omega
  have hb := bracket hg k
  refine ⟨⟨hb.1 d,hL d hd⟩,⟨?_,hb.2 d⟩⟩
  intro hu
  have h := (upper_eq_step n k d).mp hu
  apply (step_fixed hg d).mp
  refine ⟨h.1,?_⟩
  intro a ha had hs
  exact h.2 a ha had (hL a (by omega) hs)

#print axioms earliest_two_step
#print axioms triangular_history
#print axioms link_primes_ne
#print axioms chain_distinct_both
#print axioms cross_repeat_owner
#print axioms chain_gap_budget
#print axioms earliest_chain
#print axioms missed_two_sided_quadratic
#print axioms two_sided_prefix_exact

/-- The terminal right label cannot occur at any earlier left owner. -/
theorem terminal_right_exclusive {n q stride d : Nat} {S : Nat → Prop}
    (hg : Greedy n S) {x : Link n S q stride} {xs : List (Link n S q stride)}
    (h : Chain n S q stride d (x::xs)) :
    x.right ∉ ((x::xs).map Link.left) := by
  have hend : d=x.d := by cases h; rfl
  intro hm
  obtain ⟨y,hy,he⟩ := List.mem_map.mp hm
  have hy' := (chain_rows h y hy).2
  have howner := cross_repeat_owner hg y x he
  omega

/-- A nonempty pair of distinct-label streams with an exclusive endpoint
must use one extra odd label. The exact lower bound includes that cost. -/
theorem odd_two_streams (P Q : List Nat) (q k r : Nat)
    (hk : 0<k) (hP : P.Nodup) (hQ : Q.Nodup)
    (hPl : P.length=k) (hQl : Q.length=k)
    (hPb : ∀ p∈P, q≤p ∧ p%2=1)
    (hQb : ∀ p∈Q, q≤p ∧ p%2=1)
    (hrQ : r∈Q) (hrP : r∉P) :
    2*(q*k+k*(k-1))+2 ≤ P.sum+Q.sum := by
  have h1 := odd_label_sum (r::P) q (List.nodup_cons.mpr ⟨hrP,hP⟩) (by
    intro p hp
    rcases List.mem_cons.mp hp with rfl|hm
    · exact hQb p hrQ
    · exact hPb p hm)
  have h2 := odd_label_sum (Q.erase r) q (hQ.erase r) (by
    intro p hp
    exact hQb p (List.mem_of_mem_erase hp))
  have hlen := List.length_erase_of_mem hrQ
  rw [hQl] at hlen
  have he := sum_erase_nat hrQ
  rw [List.length_cons,hPl,List.sum_cons] at h1
  rw [hlen] at h2
  have ha : k+1-1=k := by omega
  rw [ha,Nat.mul_add,Nat.mul_one,Nat.add_mul,Nat.one_mul] at h1
  have hb : q*k=q*(k-1)+q := by
    calc
      q*k = q*(k-1+1) := by congr 1; omega
      _ = _ := by rw [Nat.mul_add,Nat.mul_one]
  cases k with
  | zero => omega
  | succ t =>
    simp only [Nat.succ_sub_one] at h1 h2 hb ⊢
    have hsq : (t+1)*(t+1)=t*t+2*t+1 := by
      simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]
      omega
    have hdiff : t*t=t*(t-1)+t := by
      cases t with
      | zero => decide
      | succ u =>
        rw [show u+1-1=u by omega,Nat.mul_add,Nat.mul_one]
    have ht : (t+1)*t=t*t+t := by rw [Nat.add_mul,Nat.one_mul]
    -- The sum of the two minimal streams is the next odd label
    -- plus the remaining minimal k-1 labels.
    change 2*(q*(t+1)+(t+1)*t)+2≤P.sum+Q.sum
    rw [ht]
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul] at h1 h2 hb ⊢
    omega

theorem missed_two_sided_endpoint {n q k d : Nat} {S : Nat → Prop}
    (hg : Greedy n S) (hn : 2∣n)
    (hw : ∀ p, Prime p → p<q → p∣n)
    (hd : Pos S d) (hm : ¬lower n k d) (hk : 0<k) :
    5+4*(q*k+k*(k-1))≤d := by
  obtain ⟨xs,hxs,hlen⟩ := earliest_chain hg hn hw hd hm
  cases xs with
  | nil => simp at hlen; omega
  | cons x xs =>
    have hnd := chain_distinct_both hg hxs
    have hP : ∀ p∈(x::xs).map Link.left, q≤p ∧ p%2=1 := by
      intro p hp
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hp
      exact ⟨y.hL,odd_of_candidate_factor hn (((step_fixed hg y.a).mpr y.ha).1) y.leftOwner⟩
    have hQ : ∀ p∈(x::xs).map Link.right, q≤p ∧ p%2=1 := by
      intro p hp
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hp
      exact ⟨y.hR,odd_of_candidate_factor hn (((step_fixed hg y.d).mpr y.hd).1) y.rightOwner⟩
    have hs := odd_two_streams _ _ q k x.right hk hnd.1 hnd.2
      (by simpa only [List.length_map] using hlen)
      (by simpa only [List.length_map] using hlen)
      hP hQ (by simp) (terminal_right_exclusive hg hxs)
    have hgap := chain_gap_budget hxs
    omega

#print axioms terminal_right_exclusive
#print axioms odd_two_streams
#print axioms missed_two_sided_endpoint

end Erdos460.EarliestHistory
