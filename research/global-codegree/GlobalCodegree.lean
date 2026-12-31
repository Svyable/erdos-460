import AcquisitionFixedPoint
import RootFibre

set_option autoImplicit false
set_option warningAsError true
namespace Erdos460.GlobalCodegree
open Erdos460.Acquisition

def hit (n p j : Nat) : Nat := n%p+j*p
def cofactor (n p j : Nat) : Nat := n/p-j

/-- An edge includes the actual chronological label and pending target,
not just congruence compatibility. Owners may differ between labels. -/
def Edge (n : Nat) (tau : Nat → Nat) (J p q j : Nat) : Prop :=
  Prime p ∧ Prime q ∧ q ≠ p ∧ j<J ∧ j<n/p ∧
  0<tau q ∧ tau q<hit n p j ∧ hit n p j<tau p ∧
  q ∣ cofactor n p j

def Common (n : Nat) (tau : Nat → Nat) (J p r q : Nat) : Prop :=
  ∃ j k, Edge n tau J p q j ∧ Edge n tau J r q k

def differenceBand (A B J : Nat) : List Nat :=
  (List.range (2*J-1)).map (fun i => A-B-(J-1)+i)

theorem band_bounds {A B J v : Nat} (hJ : 0<J) (hgap : J≤A-B)
    (hv : v∈differenceBand A B J) :
    0<v ∧ v≤A-B+J-1 := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
  have hi' := List.mem_range.mp hi
  omega

theorem shared_divisor_in_band {A B J q j k : Nat}
    (hJ : 0<J) (hgap : J≤A-B) (hj : j<J) (hk : k<J)
    (_hjA : j<A) (hkB : k<B) (hqj : q∣A-j) (hqk : q∣B-k) :
    ∃ v∈differenceBand A B J, q∣v := by
  let v := (A-j)-(B-k)
  have hlo : A-B-(J-1)≤v := by dsimp [v]; omega
  have hhi : v≤A-B+J-1 := by dsimp [v]; omega
  let i := v-(A-B-(J-1))
  have hi : i<2*J-1 := by dsimp [i]; omega
  refine ⟨v,List.mem_map.mpr ⟨i,List.mem_range.mpr hi,?_⟩,Nat.dvd_sub hqj hqk⟩
  dsimp [i]
  omega

theorem dvd_list_product {q : Nat} {xs : List Nat}
    (h : ∃ v∈xs, q∣v) : q∣xs.prod := by
  induction xs with
  | nil => simp at h
  | cons a t ih =>
    obtain ⟨v,hv,hd⟩ := h
    rw [List.prod_cons]
    rcases List.mem_cons.mp hv with rfl | hv
    · exact Nat.dvd_trans hd (Nat.dvd_mul_right _ _)
    · exact Nat.dvd_trans (ih ⟨v,hv,hd⟩) (Nat.dvd_mul_left _ _)

theorem list_prod_upper (xs : List Nat) (U : Nat)
    (h : ∀ x∈xs,x≤U) : xs.prod≤U^xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.prod_cons,List.length_cons,Nat.pow_succ,Nat.mul_comm (U^xs.length) U]
    exact Nat.mul_le_mul (h x (by simp)) (ih (fun a ha => h a (by simp [ha])))

theorem list_prod_positive (xs : List Nat)
    (h : ∀ x∈xs,0<x) : 0<xs.prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.prod_cons]
    exact Nat.mul_pos (h x (by simp)) (ih (fun a ha => h a (by simp [ha])))

/-- Across all actual earlier owners, the entire distinct shared-label
product divides a short interval product in quotient space. -/
theorem global_common_product {n J p r : Nat} {tau : Nat → Nat}
    (_hL : Ledger n tau) (hJ : 0<J) (hgap : J≤n/p-n/r)
    (Q : List Nat) (hnd : Q.Nodup)
    (hQ : ∀ q∈Q,Common n tau J p r q) :
    Q.prod ∣ (differenceBand (n/p) (n/r) J).prod := by
  apply MiddleDelay.RootFibre.distinct_prod_dvd hnd
  · intro q hq
    obtain ⟨j,k,hj,_⟩ := hQ q hq
    exact ⟨by have := hj.2.1.1; omega,hj.2.1.2⟩
  · intro q hq
    obtain ⟨j,k,hj,hk⟩ := hQ q hq
    exact dvd_list_product (shared_divisor_in_band hJ hgap
      hj.2.2.2.1 hk.2.2.2.1 hj.2.2.2.2.1 hk.2.2.2.2.1
      hj.2.2.2.2.2.2.2.2 hk.2.2.2.2.2.2.2.2)

theorem global_common_rank {n J p r R : Nat} {tau : Nat → Nat}
    (hL : Ledger n tau) (hJ : 0<J) (hgap : J≤n/p-n/r)
    (Q : List Nat) (hnd : Q.Nodup)
    (hQ : ∀ q∈Q,Common n tau J p r q)
    (hR : ∀ q∈Q,R≤q) :
    R^Q.length ≤ (n/p-n/r+J-1)^(2*J-1) := by
  let V := differenceBand (n/p) (n/r) J
  have hpos : 0<V.prod := list_prod_positive V (fun _ hv => (band_bounds hJ hgap hv).1)
  have hdiv : Q.prod∣V.prod := global_common_product hL hJ hgap Q hnd hQ
  have hupper := list_prod_upper V (n/p-n/r+J-1)
    (fun _ hv => (band_bounds hJ hgap hv).2)
  have hlen : V.length=2*J-1 := by simp [V,differenceBand]
  rw [hlen] at hupper
  exact Nat.le_trans (MiddleDelay.RootFibre.prod_lower hR)
    (Nat.le_trans (Nat.le_of_dvd hpos hdiv) hupper)

/-- A sufficiently large shared label cannot occur on separated quotient
windows. This excludes a zero-difference loophole. -/
theorem no_large_common {n J p r q : Nat} {tau : Nat → Nat}
    (hJ : 0<J) (hgap : J≤n/p-n/r) (hq : n/p-n/r+J-1<q) :
    ¬ Common n tau J p r q := by
  rintro ⟨j,k,hj,hk⟩
  obtain ⟨v,hv,hd⟩ := shared_divisor_in_band hJ hgap
    hj.2.2.2.1 hk.2.2.2.1 hj.2.2.2.2.1 hk.2.2.2.2.1
    hj.2.2.2.2.2.2.2.2 hk.2.2.2.2.2.2.2.2
  have hb := band_bounds hJ hgap hv
  have hl := Nat.le_of_dvd hb.1 hd
  omega

/-- In overlapping windows a large common label may survive, but only
through the identical cofactor. The signed difference is not positive. -/
theorem common_large_equal_cofactor {A B J q j k : Nat}
    (hAB : B≤A) (hj : j<J) (hk : k<J) (hjA : j<A) (hkB : k<B)
    (hq : A-B+J-1<q) (hdj : q∣A-j) (hdk : q∣B-k) :
    A-j=B-k := by
  by_cases h : A-j=B-k
  · exact h
  · by_cases hlt : A-j<B-k
    · have hd := Nat.dvd_sub hdk hdj
      have hl := Nat.le_of_dvd (by omega : 0<(B-k)-(A-j)) hd
      omega
    · have hd := Nat.dvd_sub hdj hdk
      have hl := Nat.le_of_dvd (by omega : 0<(A-j)-(B-k)) hd
      omega

/-- The exact cofactor must occur in the intersection of both windows. -/
theorem overlap_only {n J p r q : Nat} {tau : Nat → Nat}
    (hAB : n/r≤n/p) (hq : n/p-n/r+J-1<q)
    (h : Common n tau J p r q) :
    ∃ c, 0<c ∧ q∣c ∧ n/p-J<c ∧ c≤n/r ∧ n/p-n/r<J := by
  obtain ⟨j,k,hj,hk⟩ := h
  have he : n/p-j = n/r-k := common_large_equal_cofactor hAB hj.2.2.2.1 hk.2.2.2.1
    hj.2.2.2.2.1 hk.2.2.2.2.1 hq
    hj.2.2.2.2.2.2.2.2 hk.2.2.2.2.2.2.2.2
  have hjlt := hj.2.2.2.1
  have hklt := hk.2.2.2.1
  have hjpos := hj.2.2.2.2.1
  have hkpos := hk.2.2.2.2.1
  refine ⟨n/p-j,by omega,hj.2.2.2.2.2.2.2.2,?_,?_,?_⟩
  all_goals omega

#print axioms band_bounds
#print axioms shared_divisor_in_band
#print axioms global_common_product
#print axioms global_common_rank
#print axioms no_large_common
#print axioms common_large_equal_cofactor
#print axioms overlap_only
end Erdos460.GlobalCodegree

namespace Erdos460.GlobalCodegree
open Erdos460.Acquisition

/-- Recover the actual mark and actual earlier owner from an edge. -/
theorem edge_actual {n J p q j : Nat} {tau : Nat → Nat}
    (hL : Ledger n tau) (h : Edge n tau J p q j) :
    0<hit n p j ∧ hit n p j<n ∧
    Fresh n tau (tau q) ∧ q∣n-hit n p j ∧
    p∣n-hit n p j ∧ ¬ Fresh n tau (hit n p j) := by
  obtain ⟨hp,hq,hne,hj,hjpos,hb,hbd,hdt,hdiv⟩ := h
  have hdn := hL.bounded p
  have hd : hit n p j<n := by omega
  have hqown := hL.incidence q hq (by omega : tau q<n)
  have hf := ((ledger_to_schedule hL).owns q hq (tau q) (by omega : tau q<n)).mp rfl
  have he : n-hit n p j=p*cofactor n p j := by
    unfold hit cofactor
    rw [Nat.mul_sub,Nat.mul_comm p j]
    have hh := Nat.mod_add_div n p
    omega
  have hqd : q∣n-hit n p j := by
    rw [he]
    exact Nat.dvd_trans hdiv (Nat.dvd_mul_left _ _)
  have hpd : p∣n-hit n p j := by rw [he]; exact Nat.dvd_mul_right _ _
  refine ⟨by omega,hd,hf.1,hqd,hpd,?_⟩
  intro hh
  have h := hh.2 q hq hqd
  omega

/-- A weighted sum indexed by a list, with natural scaled tickets. -/
def tally {α : Type} (xs : List α) (f : α → Nat) : Nat :=
  (xs.map f).sum

theorem tally_add {α : Type} (xs : List α) (f g : α → Nat) :
    tally xs (fun x => f x+g x)=tally xs f+tally xs g := by
  induction xs with
  | nil => rfl
  | cons x t ih =>
    simp only [tally,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem tally_mul {α : Type} (xs : List α) (c : Nat) (f : α → Nat) :
    tally xs (fun x => c*f x)=c*tally xs f := by
  induction xs with
  | nil => simp [tally]
  | cons x t ih =>
    simp only [tally,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih,Nat.mul_add]

theorem tally_mono {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x∈xs,f x≤g x) : tally xs f≤tally xs g := by
  induction xs with
  | nil => simp [tally]
  | cons x t ih =>
    have ht := ih (fun y hy => h y (by simp [hy]))
    have hx := h x (by simp)
    simp only [tally,List.map_cons,List.sum_cons] at ht ⊢
    omega

theorem tally_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    tally xs (fun x => tally ys (f x))=tally ys (fun y => tally xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    induction ys with
    | nil => rfl
    | cons y t ih =>
      simp only [tally,List.map_nil,List.sum_nil,List.map_cons,List.sum_cons] at ih ⊢
      omega
  | cons x t ih =>
    have he : tally (x::t) (fun a => tally ys (f a)) =
        tally ys (f x)+tally t (fun a => tally ys (f a)) := rfl
    rw [he,ih,← tally_add]
    rfl

def bit (e : Bool) : Nat := if e then 1 else 0
def degree (P : List Nat) (E : Nat → Nat → Bool) (q : Nat) : Nat :=
  tally P (fun p => bit (E p q))
def coDegree (Q : List Nat) (E : Nat → Nat → Bool) (p r : Nat) : Nat :=
  tally Q (fun q => bit (E p q && E r q))

theorem tally_bit_filter (Q : List Nat) (f : Nat → Bool) :
    tally Q (fun q => bit (f q))=(Q.filter f).length := by
  induction Q with
  | nil => rfl
  | cons q t ih =>
    cases h : f q <;>
      simp [tally,bit,h] at ih ⊢ <;> omega

/-- A high-degree label core must pay a global weighted codegree bill.
    Includes diagonal pairs; K is the total degree, not degree minus one. -/
theorem high_degree_payment (P Q : List Nat) (E : Nat → Nat → Bool)
    (w : Nat → Nat) (K : Nat)
    (hK : ∀ q∈Q, K≤degree P E q) :
    K*tally P (fun p => w p*degree Q (fun q p => E p q) p) ≤
      tally P (fun p => w p*tally P (coDegree Q E p)) := by
  have hrow (p : Nat) :
      K*degree Q (fun q p => E p q) p ≤ tally P (coDegree Q E p) := by
    unfold degree coDegree
    rw [tally_swap]
    rw [← tally_mul]
    apply tally_mono
    intro q hq
    cases he : E p q
    · simp [bit,he]
    · have hk := hK q hq
      simpa [bit,he,degree] using hk
  rw [← tally_mul]
  apply tally_mono
  intro p _
  calc
    K*(w p*degree Q (fun q p => E p q) p) =
      w p*(K*degree Q (fun q p => E p q) p) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (hrow p)

/-- Connect the codegree used in the weighted payment to the exact
    actual-label interval-product theorem, without inventing edges. -/
theorem actual_codegree_rank {n J p r R : Nat} {tau : Nat → Nat}
    (hL : Ledger n tau) (hJ : 0<J) (hgap : J≤n/p-n/r)
    (Q : List Nat) (E : Nat → Nat → Bool) (hnd : Q.Nodup)
    (hE : ∀ t q, E t q=true → ∃ j, Edge n tau J t q j)
    (hR : ∀ q∈Q,R≤q) :
    R^(coDegree Q E p r) ≤ (n/p-n/r+J-1)^(2*J-1) := by
  let V := Q.filter (fun q => E p q && E r q)
  have hV : V.Nodup := List.filter_sublist.nodup hnd
  have hQ : ∀ q∈V,Common n tau J p r q := by
    intro q hq
    have he := Bool.and_eq_true_iff.mp (List.mem_filter.mp hq).2
    obtain ⟨j,hj⟩ := hE p q he.1
    obtain ⟨k,hk⟩ := hE r q he.2
    exact ⟨j,k,hj,hk⟩
  have hr : ∀ q∈V,R≤q := fun q hq => hR q (List.mem_filter.mp hq).1
  unfold coDegree
  rw [tally_bit_filter]
  exact global_common_rank hL hJ hgap V hV hQ hr

#print axioms edge_actual
#print axioms high_degree_payment
#print axioms actual_codegree_rank
end Erdos460.GlobalCodegree

namespace Erdos460.GlobalCodegree
open Erdos460.Acquisition

def offDegree (P : List Nat) (E : Nat → Nat → Bool) (p q : Nat) : Nat :=
  tally P (fun r => bit (decide (r≠p) && E r q))

def offCodegree (Q : List Nat) (E : Nat → Nat → Bool) (p r : Nat) : Nat :=
  if p=r then 0 else coDegree Q E p r

theorem tally_zero {α : Type} (xs : List α) :
    tally xs (fun _ => 0)=0 := by
  induction xs with
  | nil => rfl
  | cons x t ih => simp [tally] at ih ⊢; exact ih

theorem degree_split (P : List Nat) (E : Nat → Nat → Bool) (p q : Nat) :
    degree P E q =
      offDegree P E p q + tally P (fun r => bit (decide (r=p) && E r q)) := by
  unfold degree offDegree
  rw [← tally_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro r _
  by_cases hr : r=p <;> cases he : E r q <;> simp [bit,hr]

theorem diagonal_at_most_one (P : List Nat) (E : Nat → Nat → Bool)
    (p q : Nat) (hnd : P.Nodup) :
    tally P (fun r => bit (decide (r=p) && E r q)) ≤ 1 := by
  induction P with
  | nil => simp [tally]
  | cons r t ih =>
    obtain ⟨hnot,ht⟩ := List.nodup_cons.mp hnd
    by_cases he : r=p
    · subst r
      have hz : tally t (fun r => bit (decide (r=p) && E r q))=0 := by
        apply Nat.le_antisymm _ (Nat.zero_le _)
        rw [← tally_zero t]
        apply tally_mono
        intro r hr
        have hne : r≠p := fun h => hnot (h ▸ hr)
        simp [bit,hne]
      have hh : tally (p::t) (fun r => bit (decide (r=p) && E r q)) =
          bit (E p q) + tally t (fun r => bit (decide (r=p) && E r q)) := by
        simp [tally]
      rw [hh,hz,Nat.add_zero]
      cases E p q <;> decide
    · have hh : tally (r::t) (fun r => bit (decide (r=p) && E r q)) =
          tally t (fun r => bit (decide (r=p) && E r q)) := by
        simp [tally,bit,he]
      rw [hh]
      exact ih ht

theorem off_codegree_payment (P Q : List Nat) (E : Nat → Nat → Bool)
    (w : Nat → Nat) (K : Nat) (hP : P.Nodup)
    (hK : ∀ q∈Q,K+1≤degree P E q) :
    K*tally P (fun p => w p*degree Q (fun q p => E p q) p) ≤
      tally P (fun p => w p*tally P (offCodegree Q E p)) := by
  have heq (p : Nat) : tally P (offCodegree Q E p) =
      tally Q (fun q => bit (E p q)*offDegree P E p q) := by
    unfold offCodegree offDegree coDegree
    have h : tally P (fun r => if p=r then 0 else tally Q (fun q => bit (E p q && E r q))) =
        tally P (fun r => tally Q (fun q => bit (E p q)*bit (decide (r≠p) && E r q))) := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro r _
      by_cases hr : r=p
      · subst r
        simp [tally_zero,bit]
      · have hp : p≠r := Ne.symm hr
        simp only [ite_eq_right hp,decide_eq_true hr,Bool.true_and]
        apply congrArg List.sum
        apply List.map_congr_left
        intro q _
        cases E p q <;> cases E r q <;> decide
    rw [h,tally_swap]
    apply congrArg List.sum
    apply List.map_congr_left
    intro q _
    exact tally_mul P (bit (E p q)) _
  have hrow (p : Nat) : K*degree Q (fun q p => E p q) p ≤ tally P (offCodegree Q E p) := by
    rw [heq]
    unfold degree
    rw [← tally_mul]
    apply tally_mono
    intro q hq
    have hs := degree_split P E p q
    have hd := diagonal_at_most_one P E p q hP
    have h := hK q hq
    have hko : K≤offDegree P E p q := by omega
    cases he : E p q <;> simp [bit,he,hko]
  rw [← tally_mul]
  apply tally_mono
  intro p _
  calc
    K*(w p*degree Q (fun q p => E p q) p) =
        w p*(K*degree Q (fun q p => E p q) p) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (hrow p)

theorem codegree_symm (Q : List Nat) (E : Nat → Nat → Bool) (p r : Nat) :
    coDegree Q E p r = coDegree Q E r p := by
  unfold coDegree
  apply congrArg List.sum
  apply List.map_congr_left
  intro q _
  rw [Bool.and_comm]

/-- Global actual-label capacity feeds the off-diagonal high-degree bill.
    Any unseparated pair keeps its own supplied capacity. -/
theorem actual_off_diagonal_budget {n J R K : Nat} {tau : Nat → Nat}
    (hL : Ledger n tau) (hJ : 0<J) (hR0 : 0<R)
    (P Q : List Nat) (E : Nat → Nat → Bool) (w : Nat → Nat)
    (cap : Nat → Nat → Nat) (hP : P.Nodup) (hQ : Q.Nodup)
    (hE : ∀ p q, E p q=true → ∃ j, Edge n tau J p q j)
    (hR : ∀ q∈Q,R≤q)
    (hK : ∀ q∈Q,K+1≤degree P E q)
    (hc : ∀ p∈P, ∀ r∈P, p≠r →
      (J≤n/p-n/r ∧ (n/p-n/r+J-1)^(2*J-1)<R^(cap p r+1)) ∨
      (J≤n/r-n/p ∧ (n/r-n/p+J-1)^(2*J-1)<R^(cap p r+1)) ∨
      coDegree Q E p r≤cap p r) :
    K*tally P (fun p => w p*degree Q (fun q p => E p q) p) ≤
      tally P (fun p => w p*tally P (fun r => if p=r then 0 else cap p r)) := by
  apply Nat.le_trans (off_codegree_payment P Q E w K hP hK)
  apply tally_mono
  intro p hp
  apply Nat.mul_le_mul_left
  apply tally_mono
  intro r hr
  by_cases he : p=r
  · simp [offCodegree,he]
  · simp only [offCodegree,ite_eq_right he]
    rcases hc p hp r hr he with h | h | h
    · have hk := actual_codegree_rank hL hJ h.1 Q E hQ hE hR
      by_cases hle : coDegree Q E p r≤cap p r
      · exact hle
      · have hpow := Nat.pow_le_pow_right hR0
          (show cap p r+1≤coDegree Q E p r by omega)
        omega
    · have hk := actual_codegree_rank hL hJ h.1 Q E hQ hE hR
      rw [codegree_symm Q E r p] at hk
      by_cases hle : coDegree Q E p r≤cap p r
      · exact hle
      · have hpow := Nat.pow_le_pow_right hR0
          (show cap p r+1≤coDegree Q E p r by omega)
        omega
    · exact h

#print axioms degree_split
#print axioms diagonal_at_most_one
#print axioms off_codegree_payment
#print axioms actual_off_diagonal_budget
end Erdos460.GlobalCodegree

namespace Erdos460.GlobalCodegree
open Erdos460.Acquisition

def maskOK (n : Nat) (A : List Nat) : Bool :=
  A.all (fun a => decide (a<n)) &&
  (List.range n).all (fun d =>
    decide (d∈A) == A.all (fun a => decide (d≤a ∨ Nat.Coprime (n-d) (n-a))))

theorem mask_greedy {n : Nat} {A : List Nat} (h : maskOK n A=true) :
    Greedy n (fun a => a∈A) := by
  obtain ⟨hs,hc⟩ := Bool.and_eq_true_iff.mp h
  intro d
  constructor
  · intro hd
    have hdn : d<n := of_decide_eq_true ((List.all_eq_true.mp hs) d hd)
    refine ⟨hdn,?_⟩
    have hh := (List.all_eq_true.mp hc) d (List.mem_range.mpr hdn)
    have hh' : A.all (fun a => decide (d≤a ∨ Nat.Coprime (n-d) (n-a)))=true := by
      simpa [hd] using hh
    intro a ha ham
    have hco : d≤a ∨ Nat.Coprime (n-d) (n-a) :=
      of_decide_eq_true ((List.all_eq_true.mp hh') a ham)
    exact hco.resolve_left (by omega)
  · rintro ⟨hdn,hp⟩
    have hh := (List.all_eq_true.mp hc) d (List.mem_range.mpr hdn)
    have hh' : A.all (fun a => decide (d≤a ∨ Nat.Coprime (n-d) (n-a)))=true := by
      apply List.all_eq_true.mpr
      intro a ha
      apply decide_eq_true
      by_cases hle : d≤a
      · exact Or.inl hle
      · exact Or.inr (hp a (by omega) ha)
    have he : decide (d∈A) = A.all (fun a => decide (d≤a ∨ Nat.Coprime (n-d) (n-a))) := by
      simpa only [beq_iff_eq] using hh
    have hd : decide (d∈A)=true := he.trans hh'
    exact of_decide_eq_true hd

def primeOK (p : Nat) : Bool :=
  decide (1<p) && (List.range (p+1)).all
    (fun d => decide (d∣p → d=1 ∨ d=p))

theorem prime_of_check {p : Nat} (h : primeOK p=true) : Prime p := by
  obtain ⟨hp,hc⟩ := Bool.and_eq_true_iff.mp h
  have hp' : 1<p := of_decide_eq_true hp
  refine ⟨hp',?_⟩
  intro d hd
  have hle := Nat.le_of_dvd (by omega : 0<p) hd
  exact (of_decide_eq_true ((List.all_eq_true.mp hc) d
    (List.mem_range.mpr (by omega))) : d∣p → d=1 ∨ d=p) hd

def A29 : List Nat := [0,1,2,4,6,10,12,16,18,28]
def A47 : List Nat := [0,1,2,4,6,10,16,18,28,30,34,36,40,46]

/-- Genuine overlap counterexample: at n=29 two pending targets
share the same cofactor and a label larger than the gap band. -/
theorem overlap_fixture :
    ∃ tau, Ledger 29 tau ∧ Common 29 tau 1 11 13 2 ∧
      29/11-29/13+1-1<2 ∧ tau 2=1 := by
  let S : Nat → Prop := fun a => a∈A29
  have hG : Greedy 29 S := mask_greedy (A:=A29) (by decide)
  let tau := owner 29 S
  have h2 : tau 2=1 := (owner_spec hG (prime_of_check (by decide : primeOK 2=true)) (by decide)).mpr (by decide)
  have h11 : tau 11=18 := (owner_spec hG (prime_of_check (by decide : primeOK 11=true)) (by decide)).mpr (by decide)
  have h13 : tau 13=16 := (owner_spec hG (prime_of_check (by decide : primeOK 13=true)) (by decide)).mpr (by decide)
  refine ⟨tau,schedule_to_ledger (greedy_to_schedule hG),⟨0,0,?_,?_⟩,by decide,h2⟩
  · refine ⟨prime_of_check (by decide),prime_of_check (by decide),?_,?_,?_,?_,?_,?_,?_⟩
    all_goals simp [hit,cofactor,h2,h11] <;> decide
  · refine ⟨prime_of_check (by decide),prime_of_check (by decide),?_,?_,?_,?_,?_,?_,?_⟩
    all_goals simp [hit,cofactor,h2,h13] <;> decide

/-- Genuine cross-owner codegree: two labels have different actual
owners but are shared by the same pair of pending targets. -/
theorem cross_owner_fixture :
    ∃ tau, Ledger 47 tau ∧ Common 47 tau 2 7 11 2 ∧
      Common 47 tau 2 7 11 3 ∧ tau 2=1 ∧ tau 3=2 := by
  let S : Nat → Prop := fun a => a∈A47
  have hG : Greedy 47 S := mask_greedy (A:=A47) (by decide)
  let tau := owner 47 S
  have h2 : tau 2=1 := (owner_spec hG (prime_of_check (by decide : primeOK 2=true)) (by decide)).mpr (by decide)
  have h3 : tau 3=2 := (owner_spec hG (prime_of_check (by decide : primeOK 3=true)) (by decide)).mpr (by decide)
  have h7 : tau 7=40 := (owner_spec hG (prime_of_check (by decide : primeOK 7=true)) (by decide)).mpr (by decide)
  have h11 : tau 11=36 := (owner_spec hG (prime_of_check (by decide : primeOK 11=true)) (by decide)).mpr (by decide)
  refine ⟨tau,schedule_to_ledger (greedy_to_schedule hG),⟨0,0,?_,?_⟩,⟨0,1,?_,?_⟩,h2,h3⟩
  all_goals refine ⟨prime_of_check (by decide),prime_of_check (by decide),?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp [hit,cofactor,h2,h3,h7,h11] <;> decide

#print axioms mask_greedy
#print axioms overlap_fixture
#print axioms cross_owner_fixture
end Erdos460.GlobalCodegree
