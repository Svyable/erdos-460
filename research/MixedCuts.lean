import PrimeMultiplicity

/-! A single retained row family pays for cuts of both kinds of prime.
Use the full Legal graph at the same endpoint. No selected assignment
and no independent pruning of target and label fibres. -/
namespace Erdos460.Mixed
open Erdos460.Acquisition Erdos460.OwnerCuts Erdos460.PrimeTicket
open Erdos460.PrimeMultiplicity
noncomputable section
open Classical

abbrev Rel := Nat → Row → Prop
def target (p : Nat) (r : Row) : Prop := r.1 = p
def label (n Z R : Nat) (tau : Nat → Nat) (q : Nat) (r : Row) : Prop :=
  Legal n Z R tau r q

def total (w : Row → Nat) (S : List Row) := mass w (fun _ => true) S
def prices (n : Nat) (p : Nat) := (n/p)*p.log2
def primes (n : Nat) := (List.range (n+1)).filter fun p => decide (Prime p)
def live (E : Rel) (S : List Row) (p : Nat) := ∃ r ∈ S, E p r
def cost (n : Nat) (E : Rel) (S : List Row) :=
  sumBy (fun p => if live E S p then prices n p else 0) (primes n)
def bill (n A B : Nat) (E : Rel) (S : List Row) :=
  A * cost n E S + B * cost n target S

/-- Removing any nonempty subfamily loses strictly more weight than
the complete savings on all disappearing prime labels and targets. -/
def Strict (F : List Row → Nat) (w : Row → Nat) (a : Nat) (S : List Row) :=
  ∀ T : List Row, T.Sublist S → T.length < S.length →
    a * total w T + F S < a * total w S + F T

theorem descend (F : List Row → Nat) (w : Row → Nat) (a : Nat) (L : List Row) :
    ∃ S, S.Sublist L ∧ a * total w L + F S ≤ a * total w S + F L ∧ Strict F w a S := by
  by_cases h : Strict F w a L
  · exact ⟨L,List.Sublist.refl _,Nat.le_refl _,h⟩
  have ex : ∃ T : List Row, T.Sublist L ∧ T.length < L.length ∧
      a * total w L + F T ≤ a * total w T + F L := by
    apply Classical.byContradiction
    intro hx
    apply h
    intro T ht hl
    exact Nat.lt_of_not_ge (fun he => hx ⟨T,ht,hl,he⟩)
  obtain ⟨T,ht,hl,hs⟩ := ex
  obtain ⟨S,hu,hg,hc⟩ := descend F w a T
  exact ⟨S,hu.trans ht,by omega,hc⟩
termination_by L.length

private theorem plus_le {f g h : Nat → Nat} (qs : List Nat)
    (hf : ∀ q, f q + g q ≤ h q) :
    sumBy f qs + sumBy g qs ≤ sumBy h qs := by
  induction qs with
  | nil => exact Nat.le_refl _
  | cons q qs ih =>
    simp only [sumBy]
    have := hf q
    omega

theorem cost_le (n : Nat) (E : Rel) (S : List Row) : cost n E S ≤ n*n.log2 := by
  have hp : ∀ p ∈ primes n, Prime p := fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  have hn : (primes n).Nodup := List.Pairwise.filter _ List.nodup_range
  apply Nat.le_trans _ (all_multiples _ hp hn n)
  unfold cost
  generalize primes n = qs
  induction qs with
  | nil => exact Nat.le_refl _
  | cons p qs ih =>
    simp only [sumBy,prices]
    exact Nat.add_le_add (by split <;> omega) ih

def marked (E : Rel) (Q : Nat → Prop) (p : Nat) (r : Row) := Q p ∧ E p r
def incident (E : Rel) (Q : Nat → Prop) (r : Row) := ∃ p, Q p ∧ E p r

private theorem saved (n : Nat) (E : Rel) (Q : Nat → Prop) (S T : List Row)
    (hsub : T ⊆ S) (hmiss : ∀ r ∈ T, ¬ incident E Q r) :
    cost n (marked E Q) S + cost n E T ≤ cost n E S := by
  apply plus_le
  intro q
  by_cases hq : live (marked E Q) S q
  · obtain ⟨r,hr,hQ,he⟩ := hq
    have old : live E S q := ⟨r,hr,he⟩
    have no : ¬live E T q := by
      rintro ⟨t,ht,h⟩
      exact hmiss t ht ⟨q,hQ,h⟩
    rw [ite_eq_left (show live (marked E Q) S q from ⟨r,hr,hQ,he⟩), ite_eq_right no, ite_eq_left old]
    omega
  · rw [ite_eq_right hq]
    by_cases he : live E T q
    · obtain ⟨r,hr,hr'⟩ := he
      rw [ite_eq_left (show live E T q from ⟨r,hr,hr'⟩),ite_eq_left (show live E S q from ⟨r,hsub hr,hr'⟩)]
      omega
    · rw [ite_eq_right he]; omega

def picked (P : Row → Prop) (S : List Row) := S.filter (fun r => decide (P r))

theorem mem_picked {P : Row → Prop} {S : List Row} {r : Row} :
    r ∈ picked P S ↔ r ∈ S ∧ P r := by simp [picked]

private theorem split_total (P : Row → Prop) (w : Row → Nat) (S : List Row) :
    total w S = total w (picked P S) + total w (picked (fun r => ¬ P r) S) := by
  induction S with
  | nil => rfl
  | cons r S ih =>
    by_cases hr : P r <;> simp [picked,total,mass,hr] at ih ⊢ <;> omega

theorem loss {w : Row → Nat} {a : Nat} {F : List Row → Nat} {S : List Row}
    (hs : Strict F w a S) (P : Row → Prop) (hx : ∃ r ∈ S, P r) :
    F S < a * total w (picked P S) + F (picked (fun r => ¬ P r) S) := by
  obtain ⟨r,hr,hp⟩ := hx
  have lt : (picked (fun r => ¬ P r) S).length < S.length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨r,hr,by simp [hp]⟩
  have h := hs (picked (fun r => ¬ P r) S) List.filter_sublist lt
  rw [split_total P w S,Nat.mul_add] at h
  omega

/-- Mixed strict Hall inequality. The right side uses the UNION of rows
and so counts a row at most once, even for overlapping chosen stars. -/
theorem mixed_cut {n A B a : Nat} {w : Row → Nat} {E : Rel} {S : List Row}
    (hs : Strict (bill n A B E) w a S) (Q P : Nat → Prop)
    (hx : ∃ r ∈ S, incident E Q r ∨ incident target P r) :
    A*cost n (marked E Q) S + B*cost n (marked target P) S <
      a * total w (picked (fun r => incident E Q r ∨ incident target P r) S) := by
  let drop := fun r => incident E Q r ∨ incident target P r
  let T := picked (fun r => ¬ drop r) S
  have sub : T ⊆ S := List.filter_sublist.subset
  have miss (r : Row) (hr : r ∈ T) : ¬ drop r := (mem_picked.mp hr).2
  have hl := Nat.mul_le_mul_left A (saved n E Q S T sub
    (fun r hr h => miss r hr (Or.inl h)))
  have ht := Nat.mul_le_mul_left B (saved n target P S T sub
    (fun r hr h => miss r hr (Or.inr h)))
  rw [Nat.mul_add] at hl ht
  have h : bill n A B E S < a * total w (picked drop S) + bill n A B E T :=
    loss hs drop hx
  unfold bill at h
  change _ < a * total w (picked drop S)
  omega

theorem extract {n R : Nat} (hn : 0<n) (A B : Nat) (E : Rel)
    (w : Row → Nat) (L : List Row) :
    ∃ S, S.Sublist L ∧
      R * total w L ≤ R * total w S + (A+B)*n.log2 ∧
      Strict (bill n A B E) w (n*R) S := by
  obtain ⟨S,hsub,hm,hs⟩ := descend (bill n A B E) w (n*R) L
  refine ⟨S,hsub,?_,hs⟩
  have hu := Nat.add_le_add (Nat.mul_le_mul_left A (cost_le n E L))
    (Nat.mul_le_mul_left B (cost_le n target L))
  change bill n A B E L ≤ _ at hu
  apply Nat.le_of_mul_le_mul_left _ hn
  rw [Nat.mul_add,← Nat.mul_assoc,← Nat.mul_assoc,
      show n*((A+B)*n.log2)=A*(n*n.log2)+B*(n*n.log2) by rw [Nat.add_mul,Nat.mul_add]; ac_rfl]
  omega

private theorem one_cost {n q : Nat} {E : Rel} {S : List Row}
    (hp : Prime q) (hn : q ≤ n) (hx : live E S q) :
    prices n q ≤ cost n (marked E (fun x => x=q)) S := by
  have hq : q ∈ primes n := List.mem_filter.mpr
    ⟨List.mem_range.mpr (by omega),by simp [hp]⟩
  have hy : live (marked E (fun x => x=q)) S q := by
    obtain ⟨r,hr,he⟩ := hx
    exact ⟨r,hr,rfl,he⟩
  unfold cost
  generalize primes n = qs at *
  induction qs with
  | nil => simp at hq
  | cons p ps ih =>
    rw [sumBy]
    rcases List.mem_cons.mp hq with rfl|ht
    · rw [ite_eq_left hy]
      omega
    · exact Nat.le_trans (ih ht) (Nat.le_add_left _ _)

theorem label_cut {n A B a q : Nat} {w : Row → Nat} {E : Rel} {S : List Row}
    (hs : Strict (bill n A B E) w a S) (hp : Prime q) (hn : q ≤ n) (hx : live E S q) :
    A*prices n q < a*total w (picked (E q) S) := by
  have low := Nat.mul_le_mul_left A (one_cost hp hn hx)
  have high := mixed_cut hs (fun x => x=q) (fun _ => False) (by
    obtain ⟨r,hr,he⟩ := hx
    exact ⟨r,hr,Or.inl ⟨q,rfl,he⟩⟩)
  have he : (fun r => incident E (fun x => x=q) r ∨ incident target (fun _ => False) r) =
      E q := by funext r; simp [incident]
  rw [he] at high
  omega

theorem target_cut {n A B a p : Nat} {w : Row → Nat} {E : Rel} {S : List Row}
    (hs : Strict (bill n A B E) w a S) (hp : Prime p) (hn : p ≤ n) (hx : live target S p) :
    B*prices n p < a*total w (picked (target p) S) := by
  have low := Nat.mul_le_mul_left B (one_cost hp hn hx)
  have high := mixed_cut hs (fun _ => False) (fun x => x=p) (by
    obtain ⟨r,hr,he⟩ := hx
    exact ⟨r,hr,Or.inr ⟨p,rfl,he⟩⟩)
  have he : (fun r => incident E (fun _ => False) r ∨ incident target (fun x => x=p) r) =
      target p := by funext r; simp [incident]
  rw [he] at high
  omega

theorem target_ticket {n p R D w : Nat} (hp : 0 < p) (hn : p ≤ n)
    (hw : p*w ≤ D*p.log2) :
    n*R*w ≤ (2*R*D)*prices n p := by
  have hdiv := Nat.div_pos hn hp
  have h₁ := Nat.mul_le_mul_right p (show 1 ≤ n/p by omega)
  rw [Nat.one_mul] at h₁
  have h₂ := Nat.lt_div_mul_add (a := n) hp
  have h₃ : n ≤ 2*(n/p*p) := by omega
  unfold prices
  calc
    _ ≤ 2*(n/p*p)*R*w := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h₃)
    _ = 2*R*(n/p)*(p*w) := by ac_rfl
    _ ≤ 2*R*(n/p)*(D*p.log2) := Nat.mul_le_mul_left _ hw
    _ = _ := by ac_rfl

private theorem many {a K C : Nat} {w : Row → Nat} {S : List Row}
    (hh : K*C < a*total w S) (ht : ∀ r ∈ S, a*w r ≤ C) :
    K < S.length := by
  have aux (T : List Row) (h : ∀ r ∈ T, a*w r ≤ C) :
      a*total w T ≤ T.length*C := by
    induction T with
    | nil => simp [total,mass]
    | cons r rs ih =>
      have hi := ih (fun y hy => h y (by simp [hy]))
      have hr := h r (by simp)
      change a*(w r+total w rs) ≤ (rs.length+1)*C
      rw [Nat.mul_add,Nat.add_mul,Nat.one_mul]
      omega
  exact Nat.lt_of_not_ge (fun h => Nat.not_le_of_gt hh
    (Nat.le_trans (aux S ht) (Nat.mul_le_mul_right C h)))

def Good (n D J : Nat) (w : Row → Nat) (r : Row) :=
  Prime r.1 ∧ r.1 ≤ n ∧ r.1*w r ≤ D*r.1.log2 ∧ r.2 < J ∧ r.2 < n/r.1

/-- Every surviving target admits many slots and every incident legal label
sees many different target primes in this very same family. -/
theorem simultaneous_degrees {n Z R J K H D : Nat} {tau : Nat → Nat}
    {S : List Row} {w : Row → Nat}
    (hR : 0 < R) (hz : R ≤ Z) (hj : J ≤ Z)
    (hs : Strict (bill n (K*(8*D)) (H*(2*R*D)) (label n Z R tau)) w (n*R) S)
    (hd : S.Nodup) (hg : ∀ r ∈ S, Good n D J w r) :
    (∀ q, live (label n Z R tau) S q →
      K < (picked (label n Z R tau q) S).length ∧
        ((picked (label n Z R tau q) S).map Prod.fst).Nodup) ∧
    (∀ p, live target S p → H < (picked (target p) S).length) := by
  constructor
  · intro q hx
    obtain ⟨r,hr,he⟩ := hx
    have hq := he.1
    have hlarge := he.2.2.2.1
    have hqn : q ≤ n := by
      have ha := Nat.mul_le_mul_right q hR
      rw [Nat.one_mul] at ha
      have hb := he.2.2.2.2.2.2
      have hc := (hg r hr).2.1
      omega
    have bound := label_cut hs hq hqn ⟨r,hr,he⟩
    rw [Nat.mul_assoc K] at bound
    constructor
    · refine many bound ?_
      intro s h
      obtain ⟨hm,he'⟩ := mem_picked.mp h
      exact ticket_floor hq.1 hR (by omega) he'.2.2.2.2.2.2 hqn (hg s hm).2.2.1
    · apply label_fibre_distinct_targets (show J < q by omega) _ (List.filter_sublist.nodup hd)
      intro s h
      obtain ⟨hm,he'⟩ := mem_picked.mp h
      exact ⟨(hg s hm).2.2.2.1,(hg s hm).2.2.2.2,he'.2.2.1⟩
  · intro p hx
    obtain ⟨r,hr,he⟩ := hx
    unfold target at he
    subst p
    have hp := hg r hr
    have bound := target_cut hs hp.1 hp.2.1 ⟨r,hr,rfl⟩
    rw [Nat.mul_assoc H] at bound
    refine many bound ?_
    intro s h
    obtain ⟨hm,he'⟩ := mem_picked.mp h
    have good := hg s hm
    unfold target at he'
    rw [← he']
    exact target_ticket (Nat.lt_trans Nat.zero_lt_one good.1.1) good.2.1 good.2.2.1

/-- Slot separation holds for every legal assignment on one retained target. -/
theorem distinct_blockers {n Z R J D p : Nat} {tau : Nat → Nat}
    {S : List Row} {w : Row → Nat} (hj : J ≤ Z)
    (hd : S.Nodup) (hg : ∀ r ∈ S, Good n D J w r)
    (f : Row → Nat) (hf : ∀ r ∈ S, Legal n Z R tau r (f r)) :
    ((picked (target p) S).map f).Nodup := by
  have nd : (picked (target p) S).Nodup := List.filter_sublist.nodup hd
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ (List.nodup_iff_pairwise_ne.mp nd)
  intro a b ha hb hne he
  obtain ⟨ha',hap⟩ := mem_picked.mp ha
  obtain ⟨hb',hbp⟩ := mem_picked.mp hb
  unfold target at hap hbp
  have ga := hg a ha'
  have gb := hg b hb'
  have la := hf a ha'
  have lb := hf b hb'
  rw [← he] at lb
  have ht := la.2.2.2.1
  have h₁ := ga.2.2.2.2
  have h₂ := gb.2.2.2.2
  have d₁ := la.2.2.1
  have d₂ := lb.2.2.1
  rw [hap] at h₁ d₁
  rw [hbp] at h₂ d₂
  have eq := cofactor_slot_unique (show J < f a by omega)
    ga.2.2.2.1 gb.2.2.2.1 h₁ h₂ d₁ d₂
  exact hne (Prod.ext (hap.trans hbp.symm) eq)

/-- One actual endpoint, one family and both prime inventories.
The budget bounds mass lost in finding the family, rather than its size. -/
theorem actual_joint_core {n Z R J K H D : Nat} {tau : Nat → Nat}
    {L : List Row} {w : Row → Nat} (ledger : Ledger n tau) (hn : 0<n)
    (hR : 0<R) (hz : R≤Z) (hj : J≤Z) (hd : L.Nodup)
    (hg : ∀ r ∈ L, Good n D J w r)
    (hc : ∀ r ∈ L, ∃ q, label n Z R tau q r) :
    ∃ S, S.Sublist L ∧
      R * total w L ≤ R * total w S + (K*(8*D)+H*(2*R*D))*n.log2 ∧
      (∀ Q P : Nat → Prop, (∃ r ∈ S, incident (label n Z R tau) Q r ∨ incident target P r) →
        K*(8*D)*cost n (marked (label n Z R tau) Q) S +
        H*(2*R*D)*cost n (marked target P) S <
          n*R*total w (picked (fun r => incident (label n Z R tau) Q r ∨ incident target P r) S)) ∧
      (∀ q, live (label n Z R tau) S q →
        K < (picked (label n Z R tau q) S).length ∧
          ((picked (label n Z R tau q) S).map Prod.fst).Nodup) ∧
      (∀ p, live target S p → H < (picked (target p) S).length) ∧
      (∀ r ∈ S, ∃ q, label n Z R tau q r) ∧
      (∀ r ∈ S, ∀ q, label n Z R tau q r →
        q ∣ SeedRetirement.hit n r.1 r.2 - tau q) := by
  obtain ⟨S,hsub,hm,hs⟩ := extract (R:=R) hn (K*(8*D)) (H*(2*R*D)) (label n Z R tau) w L
  have gs : ∀ r ∈ S, Good n D J w r := fun r h => hg r (hsub.subset h)
  obtain ⟨hl,ht⟩ := simultaneous_degrees hR hz hj hs (hsub.nodup hd) gs
  refine ⟨S,hsub,hm,mixed_cut hs,hl,ht,fun r h => hc r (hsub.subset h),?_⟩
  intro r hr q hq
  have gm := gs r hr
  have hjn := gm.2.2.2.2
  have hp := gm.1.1
  have pos : 0 < n-SeedRetirement.hit n r.1 r.2 := by
    rw [SeedRetirement.hit_factor hjn]
    exact Nat.mul_pos (by omega) (by unfold SeedRetirement.cofactor; omega)
  exact legal_owner_progression ledger hjn (by omega) hq

private theorem small_prime {p : Nat} (hp : 1 < p)
    (h : ∀ d : Fin (p+1), d.val ∣ p → d.val = 1 ∨ d.val = p) :
    Prime p := by
  refine ⟨hp, ?_⟩
  intro d hd
  have hle := Nat.le_of_dvd (by omega : 0 < p) hd
  exact h ⟨d, by omega⟩ hd

private theorem early {tau : Nat → Nat} (h : Ledger 73 tau) :
    tau 2 = 1 ∧ tau 3 = 1 := by
  have hs := ledger_to_schedule h
  have hsel : Fresh 73 tau 1 := by
    apply ((schedule_to_greedy hs) 1).mpr
    refine ⟨by decide,?_⟩
    intro b hb _
    rw [show b=0 by omega]
    decide
  exact ⟨(hs.owns 2 (small_prime (by decide) (by decide)) 1 (by decide)).mpr ⟨hsel,by decide⟩,
    (hs.owns 3 (small_prime (by decide) (by decide)) 1 (by decide)).mpr ⟨hsel,by decide⟩⟩

theorem graph_73 {tau : Nat → Nat} (h : Ledger 73 tau) (q : Nat) :
    (label 73 1 1 tau q (11,0) ↔ q=2 ∨ q=3) ∧
    (label 73 1 1 tau q (29,0) ↔ q=2) := by
  obtain ⟨h2,h3⟩ := early h
  constructor
  · constructor
    · intro he
      have hd : q ∣ 6 := he.2.2.1
      have hu := Nat.le_of_dvd (by decide : 0<6) hd
      have hp := he.1.1
      have h6 : q ≠ 6 := by
        intro eq
        subst q
        have := he.1.2 2 (by decide)
        omega
      have ht : ∀ x : Fin 7, x.val ∣ 6 → x.val=1 ∨ x.val=2 ∨ x.val=3 ∨ x.val=6 := by decide
      have hc : q=1 ∨ q=2 ∨ q=3 ∨ q=6 := ht ⟨q,by omega⟩ hd
      omega
    · rintro (rfl|rfl)
      · refine ⟨small_prime (by decide) (by decide),by decide,by decide,by decide,?_⟩
        rw [h2]; decide
      · refine ⟨small_prime (by decide) (by decide),by decide,by decide,by decide,?_⟩
        rw [h3]; decide
  · constructor
    · intro he
      have hd : q ∣ 2 := he.2.2.1
      have hu := Nat.le_of_dvd (by decide : 0<2) hd
      have hp := he.1.1
      omega
    · rintro rfl
      refine ⟨small_prime (by decide) (by decide),by decide,by decide,by decide,?_⟩
      rw [h2]; decide

def witnessWeight (r : Row) : Nat := if r.1 = 11 then 87 else 44

/-- The isolated label cuts, the isolated target cuts and the full cut
all pass. The mixed cut {label 3, target 11} fails even weak expansion.
Here A=1 and B=352 are free rates in mixed_cut. -/
theorem one_sided_73 :
    24 < 6351 ∧ 36 < 6351+3212 ∧ 36+24 < 6351+3212 ∧
    352*18 < 6351 ∧ 352*8 < 3212 ∧
    36+24+352*(18+8) < 6351+3212 ∧ 6351 < 24+352*18 ∧
    prices 73 2 = 36 ∧ prices 73 3 = 24 ∧ prices 73 11 = 18 ∧ prices 73 29 = 8 ∧
    73*witnessWeight (11,0) = 6351 ∧ 73*witnessWeight (29,0) = 3212 := by decide

theorem mixed_failure_73 {tau : Nat → Nat} (h : Ledger 73 tau) :
    ¬ Strict (bill 73 1 352 (label 73 1 1 tau)) witnessWeight 73 [(11,0),(29,0)] := by
  intro hs
  let L : List Row := [(11,0),(29,0)]
  let E := label 73 1 1 tau
  have h3 : E 3 (11,0) := (graph_73 h 3).1.mpr (Or.inr rfl)
  have h29 : ¬ E 3 (29,0) := fun he => absurd ((graph_73 h 3).2.mp he) (by decide)
  have l : live E L 3 := ⟨(11,0),by simp [L],h3⟩
  have t : live target L 11 := ⟨(11,0),by simp [L],rfl⟩
  have lo : 24 ≤ cost 73 (marked E (fun x => x=3)) L :=
    one_cost (n:=73) (q:=3) (small_prime (by decide) (by decide)) (by decide) l
  have hi : 18 ≤ cost 73 (marked target (fun x => x=11)) L :=
    one_cost (n:=73) (q:=11) (small_prime (by decide) (by decide)) (by decide) t
  have hh := mixed_cut hs (fun x => x=3) (fun x => x=11)
    ⟨(11,0), by simp, Or.inl ⟨3,rfl,h3⟩⟩
  have he : picked (fun r => incident E (fun x => x=3) r ∨ incident target (fun x => x=11) r)
      L = [(11,0)] := by
    simp [picked,incident,target,L,h29]
  change 1 * cost 73 (marked E (fun x => x=3)) L + 352 * cost 73 (marked target (fun x => x=11)) L <
    73*total witnessWeight (picked (fun r => incident E (fun x => x=3) r ∨
      incident target (fun x => x=11) r) L) at hh
  rw [he,show 73 * total witnessWeight [(11,0)] = 6351 by decide] at hh
  omega

end
#print axioms label_cut
#print axioms target_cut
#print axioms target_ticket
#print axioms simultaneous_degrees
#print axioms distinct_blockers
#print axioms actual_joint_core
#print axioms graph_73
#print axioms one_sided_73
#print axioms mixed_failure_73
#print axioms descend
#print axioms cost_le
#print axioms mixed_cut
#print axioms extract
end Erdos460.Mixed
