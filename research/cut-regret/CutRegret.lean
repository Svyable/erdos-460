import CutSynergy

set_option warningAsError true

/-! A conserved regret potential for coupled owner cuts. All cuts use one
fixed endpoint, row inventory and global owner capacity list. -/
namespace Erdos460.CutRegret
open Erdos460.OwnerCuts Erdos460.CutSynergy

abbrev Cut := Nat → Bool

structure CutModel where
  tau : Nat → Nat
  labels : Row → List Nat
  w : Row → Nat
  cap : Nat → Nat
  rows : List Row
  owners : List Nat

def deficit (P : CutModel) (U : Cut) : Int :=
  signedDeficit P.tau P.labels P.w P.cap U P.rows P.owners

def regret (P : CutModel) (M : Int) (U : Cut) : Int :=
  M - deficit P U

def splitMass (P : CutModel) (U V : Cut) : Int :=
  mass P.w (splitRows P.tau P.labels U V) P.rows

def UpperBound (P : CutModel) (M : Int) : Prop :=
  ∀ U : Cut, deficit P U ≤ M

def Covers (P : CutModel) : Prop :=
  ∀ r ∈ P.rows, ∀ q ∈ P.labels r, P.tau q ∈ P.owners

/-- Exact conservation: joining two cuts spends their regret on the
union, intersection and newly forced split rows. -/
theorem regret_identity (P : CutModel) (M : Int) (U V : Cut) :
    regret P M (join U V) + regret P M (meet U V) +
      splitMass P U V = regret P M U + regret P M V := by
  have h := signed_cut_identity P.tau P.labels P.w P.cap U V P.rows P.owners
  unfold regret deficit splitMass
  omega

theorem regret_nonneg (P : CutModel) (M : Int) (h : UpperBound P M) (U : Cut) :
    0 ≤ regret P M U := by
  unfold regret
  have hh := h U
  omega

theorem splitMass_nonneg (P : CutModel) (U V : Cut) : 0 ≤ splitMass P U V := by
  unfold splitMass
  omega

/-- Two exact optimizers have no positive interaction mass and both
their union and intersection remain optimal. -/
theorem optimal_cuts_stable (P : CutModel) (M : Int) (h : UpperBound P M)
    (U V : Cut) (hU : deficit P U = M) (hV : deficit P V = M) :
    deficit P (join U V) = M ∧ deficit P (meet U V) = M ∧
      splitMass P U V = 0 := by
  have h1 := regret_identity P M U V
  have h2 := regret_nonneg P M h (join U V)
  have h3 := regret_nonneg P M h (meet U V)
  have h4 := splitMass_nonneg P U V
  unfold regret at h1 h2 h3
  exact ⟨by omega,by omega,by omega⟩

/-- Quantitative two-cut stability needs only a common upper bound,
not an LP optimizer or a max-flow computation. -/
theorem near_optimal_split_le (P : CutModel) (M e f : Int)
    (h : UpperBound P M) (U V : Cut)
    (hU : M-e ≤ deficit P U) (hV : M-f ≤ deficit P V) :
    splitMass P U V ≤ e+f ∧ regret P M (join U V) ≤ e+f ∧
      regret P M (meet U V) ≤ e+f := by
  have h1 := regret_identity P M U V
  have h2 := regret_nonneg P M h (join U V)
  have h3 := regret_nonneg P M h (meet U V)
  have h4 := splitMass_nonneg P U V
  unfold regret at h1 h2 h3 ⊢
  exact ⟨by omega,by omega,by omega⟩

def unionChain : Cut → List Cut → Cut
  | U, [] => U
  | U, V::vs => unionChain (join U V) vs

def regretSum (P : CutModel) (M : Int) : List Cut → Int
  | [] => 0
  | V::vs => regret P M V + regretSum P M vs

def spliceSum (P : CutModel) : Cut → List Cut → Int
  | _, [] => 0
  | U, V::vs => splitMass P U V + spliceSum P (join U V) vs

def meetRegretSum (P : CutModel) (M : Int) : Cut → List Cut → Int
  | _, [] => 0
  | U, V::vs => regret P M (meet U V) + meetRegretSum P M (join U V) vs

/-- Exact multi-cut telescoping. Each successive interaction is paid
once, with the current union rather than an independently priced cut. -/
theorem chain_accounting (P : CutModel) (M : Int) (U : Cut) (vs : List Cut) :
    regret P M (unionChain U vs) + meetRegretSum P M U vs +
      spliceSum P U vs = regret P M U + regretSum P M vs := by
  induction vs generalizing U with
  | nil => simp [unionChain,meetRegretSum,spliceSum,regretSum]
  | cons V vs ih =>
    have h := regret_identity P M U V
    have hh := ih (join U V)
    simp only [unionChain,meetRegretSum,spliceSum,regretSum]
    omega

theorem spliceSum_nonneg (P : CutModel) (U : Cut) (vs : List Cut) :
    0 ≤ spliceSum P U vs := by
  induction vs generalizing U with
  | nil => simp [spliceSum]
  | cons V vs ih =>
    have h1 := splitMass_nonneg P U V
    have h2 := ih (join U V)
    simp only [spliceSum]
    omega

theorem meetRegretSum_nonneg (P : CutModel) (M : Int) (h : UpperBound P M)
    (U : Cut) (vs : List Cut) : 0 ≤ meetRegretSum P M U vs := by
  induction vs generalizing U with
  | nil => simp [meetRegretSum]
  | cons V vs ih =>
    have h1 := regret_nonneg P M h (meet U V)
    have h2 := ih (join U V)
    simp only [meetRegretSum]
    omega

theorem chain_interaction_budget (P : CutModel) (M : Int) (h : UpperBound P M)
    (U : Cut) (vs : List Cut) :
    spliceSum P U vs ≤ regret P M U + regretSum P M vs ∧
    regret P M (unionChain U vs) ≤ regret P M U + regretSum P M vs := by
  have h1 := chain_accounting P M U vs
  have h2 := spliceSum_nonneg P U vs
  have h3 := meetRegretSum_nonneg P M h U vs
  have h4 := regret_nonneg P M h (unionChain U vs)
  exact ⟨by omega,by omega⟩

/-- For an actual positive row, zero total split mass rules out that
row being newly forced by the union. -/
private theorem row_le_mass (w : Row → Nat) (pick : Row → Bool)
    (rs : List Row) (r : Row) (hr : r ∈ rs) (hp : pick r = true) :
    w r ≤ mass w pick rs := by
  induction rs with
  | nil => simp at hr
  | cons s ss ih =>
    rcases List.mem_cons.mp hr with he|he
    · subst s
      simp [mass,hp]
    · have h := ih he
      cases hs : pick s <;> simp [mass,hs] <;> omega

theorem optimal_positive_row_no_split (P : CutModel) (M : Int)
    (h : UpperBound P M) (U V : Cut)
    (hU : deficit P U = M) (hV : deficit P V = M)
    (r : Row) (hr : r ∈ P.rows) (hw : 0 < P.w r) :
    splitRows P.tau P.labels U V r = false := by
  have hz := (optimal_cuts_stable P M h U V hU hV).2.2
  cases hs : splitRows P.tau P.labels U V r
  · rfl
  · have hh := row_le_mass P.w (splitRows P.tau P.labels U V) P.rows r hr hs
    unfold splitMass at hz
    omega

/-- Actual Legal adapter. A positive row forced by a union of two
maximizers was already forced by one of them, using ALL legal labels. -/
theorem actual_optimal_row_union {n Z R : Nat} (P : CutModel) (M : Int)
    (h : UpperBound P M) (U V : Cut)
    (hU : deficit P U = M) (hV : deficit P V = M)
    (r : Row) (hr : r ∈ P.rows) (hw : 0 < P.w r)
    (hcomplete : ∀ q, q ∈ P.labels r ↔ Legal n Z R P.tau r q)
    (hjoin : ∀ q, Legal n Z R P.tau r q → join U V (P.tau q) = true) :
    (∀ q, Legal n Z R P.tau r q → U (P.tau q) = true) ∨
    (∀ q, Legal n Z R P.tau r q → V (P.tau q) = true) := by
  have hno := optimal_positive_row_no_split P M h U V hU hV r hr hw
  have hJ := (actual_forced_iff hcomplete (join U V)).mpr hjoin
  unfold splitRows at hno
  rw [hJ] at hno
  have hs : (forced P.tau P.labels U r || forced P.tau P.labels V r) = true := by
    cases h1 : forced P.tau P.labels U r <;>
      cases h2 : forced P.tau P.labels V r <;> simp_all
  rcases Bool.or_eq_true_iff.mp hs with h1|h2
  · exact Or.inl ((actual_forced_iff hcomplete U).mp h1)
  · exact Or.inr ((actual_forced_iff hcomplete V).mp h2)

/-- Finite owner masks, explicitly represented as total Boolean cuts. -/
def paint (U : Cut) (a : Nat) (v : Bool) : Cut :=
  fun b => if b=a then v else U b

def masks : List Nat → List Cut
  | [] => [fun _ => false]
  | a::as => (masks as).map (fun U => paint U a false) ++
      (masks as).map (fun U => paint U a true)

theorem masks_cover (owners : List Nat) (U : Cut) :
    ∃ V ∈ masks owners, ∀ b ∈ owners, V b = U b := by
  induction owners with
  | nil => exact ⟨fun _ => false,by simp [masks],by simp⟩
  | cons a as ih =>
    obtain ⟨W,hW,he⟩ := ih
    refine ⟨paint W a (U a),?_,?_⟩
    · unfold masks
      cases h : U a
      · exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨W,hW,by rw [h]⟩))
      · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨W,hW,by rw [h]⟩))
    · intro b hb
      by_cases h : b=a
      · subst b
        simp [paint]
      · have hb' : b ∈ as := (List.mem_cons.mp hb).resolve_left h
        simp [paint,h,he b hb']

private theorem forced_congr (P : CutModel) (U V : Cut) (r : Row)
    (h : ∀ q ∈ P.labels r, U (P.tau q)=V (P.tau q)) :
    forced P.tau P.labels U r = forced P.tau P.labels V r := by
  apply Bool.eq_iff_iff.mpr
  change forced P.tau P.labels U r = true ↔ forced P.tau P.labels V r = true
  simp only [forced,List.all_eq_true]
  constructor
  · intro hU q hq
    rw [← h q hq]
    exact hU q hq
  · intro hV q hq
    rw [h q hq]
    exact hV q hq

private theorem mass_congr (w : Row → Nat) (f g : Row → Bool) (rs : List Row)
    (h : ∀ r ∈ rs, f r=g r) : mass w f rs=mass w g rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have hh := h r (by simp)
    have ht := ih (fun s hs => h s (List.mem_cons_of_mem r hs))
    simp only [mass,hh,ht]

private theorem cap_congr (c : Nat → Nat) (U V : Cut) (os : List Nat)
    (h : ∀ b ∈ os, U b=V b) : capMass c U os=capMass c V os := by
  induction os with
  | nil => rfl
  | cons b os ih =>
    have hh := h b (by simp)
    have ht := ih (fun a ha => h a (List.mem_cons_of_mem b ha))
    simp only [capMass,hh,ht]

theorem deficit_congr (P : CutModel) (hcover : Covers P) (U V : Cut)
    (h : ∀ b ∈ P.owners, U b=V b) : deficit P U=deficit P V := by
  have hm := mass_congr P.w (forced P.tau P.labels U) (forced P.tau P.labels V)
    P.rows (fun r hr => forced_congr P U V r (fun q hq => h _ (hcover r hr q hq)))
  have hc := cap_congr P.cap U V P.owners h
  unfold deficit signedDeficit
  rw [hm,hc]

private theorem list_max {α : Type} (f : α → Int) (xs : List α) (hne : xs ≠ []) :
    ∃ x ∈ xs, ∀ y ∈ xs, f y ≤ f x := by
  induction xs with
  | nil => exact False.elim (hne rfl)
  | cons a as ih =>
    by_cases ha : as=[]
    · subst as
      exact ⟨a,by simp,fun y hy => by have he : y=a := by simpa using hy; subst y; omega⟩
    · obtain ⟨b,hb,hm⟩ := ih ha
      by_cases hab : f a ≤ f b
      · refine ⟨b,List.mem_cons_of_mem a hb,?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with he|he
        · subst y; exact hab
        · exact hm y he
      · refine ⟨a,by simp,?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with he|he
        · subst y; omega
        · have h := hm y he
          omega

/-- The common upper bound can be taken to be an attained exact maximum.
There is no hidden compactness or infinite-mask assumption. -/
theorem max_exists (P : CutModel) (hcover : Covers P) :
    ∃ M : Int, ∃ U : Cut, UpperBound P M ∧ deficit P U=M := by
  obtain ⟨V,hV,_⟩ := masks_cover P.owners (fun _ => false)
  have hn : masks P.owners ≠ [] := by
    intro he
    rw [he] at hV
    simp at hV
  obtain ⟨U,_hU,hm⟩ := list_max (deficit P) (masks P.owners) hn
  refine ⟨deficit P U,U,?_,rfl⟩
  intro W
  obtain ⟨W',hW',he⟩ := masks_cover P.owners W
  rw [← deficit_congr P hcover W' W he]
  exact hm W' hW'

def exampleModel : CutModel :=
  ⟨id,fun _ => [1,2],fun _ => 3,fun _ => 1,[(5,1)],[1,2]⟩

/-- Exact illustrative normalized control: two individually suboptimal
cuts spend their regrets to expose the new joint row. -/
theorem split_control :
    splitMass exampleModel (fun b => decide (b=1)) (fun b => decide (b=2))=3 ∧
    deficit exampleModel (fun b => decide (b=1)) = -1 ∧
    deficit exampleModel (fun b => decide (b=2)) = -1 ∧
    deficit exampleModel (join (fun b => decide (b=1)) (fun b => decide (b=2)))=1 := by
  decide

theorem empty_chain_control (P : CutModel) (U : Cut) :
    spliceSum P U []=0 := rfl

#print axioms regret_identity
#print axioms regret_nonneg
#print axioms splitMass_nonneg
#print axioms optimal_cuts_stable
#print axioms near_optimal_split_le
#print axioms chain_accounting
#print axioms spliceSum_nonneg
#print axioms meetRegretSum_nonneg
#print axioms chain_interaction_budget
#print axioms optimal_positive_row_no_split
#print axioms actual_optimal_row_union
#print axioms masks_cover
#print axioms deficit_congr
#print axioms max_exists
#print axioms split_control
#print axioms empty_chain_control
end Erdos460.CutRegret
