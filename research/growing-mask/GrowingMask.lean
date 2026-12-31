import RootFibre

namespace Erdos460.GrowingMask
open MiddleDelay
open MiddleDelay.RootFibre

/-- Congruences already imposed by a wheel are exact, not random. -/
theorem fixed_mask {p Q r k : Nat} (h : p ∣ Q) :
    (r+Q*k)%p = r%p := by
  rw [Nat.add_mod,Nat.mul_mod,Nat.dvd_iff_mod_eq_zero.mp h]
  simp

/-- Two forbidden endpoint residues agree exactly when the gap
    is divisible by the sieving prime. -/
theorem same_residue_iff {p a b : Nat} (hab : a ≤ b) :
    b%p = a%p ↔ p ∣ b-a := by
  constructor
  · intro h
    have hb := Nat.mod_add_div b p
    have ha := Nat.mod_add_div a p
    have he : b-a=p*(b/p)-p*(a/p) := by omega
    rw [he]
    exact Nat.dvd_sub (Nat.dvd_mul_right p _) (Nat.dvd_mul_right p _)
  · exact residue_of_hit hab

def allowed (p a b : Nat) : List Nat :=
  ((List.range p).erase (a%p)).erase (b%p)

/-- Count actual residue classes, including equality of the two exclusions. -/
theorem allowed_count {p a b : Nat} (hp : 0<p) (hab : a≤b) :
    (allowed p a b).length = if p ∣ b-a then p-1 else p-2 := by
  have ha : a%p ∈ List.range p := List.mem_range.mpr (Nat.mod_lt _ hp)
  have hb : b%p ∈ List.range p := List.mem_range.mpr (Nat.mod_lt _ hp)
  have hm : b%p ∈ (List.range p).erase (a%p) ↔ b%p ≠ a%p := by
    rw [List.Nodup.mem_erase_iff List.nodup_range]
    simp [hb]
  unfold allowed
  rw [List.length_erase,List.length_erase_of_mem ha,List.length_range]
  by_cases h : p ∣ b-a
  · have he := (same_residue_iff hab).mpr h
    have hn : b%p ∉ (List.range p).erase (a%p) :=
      fun hh => (hm.mp hh) he
    simp [h,hn]
  · have he : b%p ≠ a%p := fun hh => h ((same_residue_iff hab).mp hh)
    simp [h,hm.mpr he]
    omega

def hits (P : List Nat) (h : Nat) : List Nat :=
  P.filter (fun p => decide (p ∣ h))

def jointNum (p h : Nat) : Nat :=
  p*(if p ∣ h then p-1 else p-2)

def marginalNum (p : Nat) : Nat := (p-1)*(p-1)

/-- Matched exclusions cost at most (Y+1)/Y, unmatched exclusions
    never increase the pair-to-product ratio. Cross-multiplied. -/
theorem matched_ratio {p Y : Nat} (hp : Y < p) (hY : 1≤Y) :
    p*(p-1)*Y ≤ marginalNum p*(Y+1) := by
  have hle : Y ≤ p-1 := by omega
  have h1 : p*Y ≤ (p-1)*(Y+1) := by
    rw [Nat.mul_add,Nat.mul_one,Nat.sub_mul]
    omega
  unfold marginalNum
  calc
    p*(p-1)*Y = (p*Y)*(p-1) := by ac_rfl
    _ ≤ ((p-1)*(Y+1))*(p-1) := Nat.mul_le_mul_right _ h1
    _ = (p-1)*(p-1)*(Y+1) := by ac_rfl

theorem unmatched_ratio {p : Nat} (hp : 2≤p) :
    p*(p-2) ≤ marginalNum p := by
  unfold marginalNum
  rw [Nat.mul_sub,Nat.sub_mul,Nat.mul_sub,Nat.mul_one,Nat.one_mul]
  have hmul : p*2= p+p := by omega
  rw [hmul]
  omega

/-- A small relative pair bound uses only the factors of the actual
    gap. No independence of whole endpoint events is assumed. -/
theorem pair_product_bound (P : List Nat) (h Y : Nat)
    (hY : 1≤Y) (hP : ∀ p ∈ P, Y<p) :
    (P.map (fun p => jointNum p h)).prod * Y^(hits P h).length ≤
      (P.map marginalNum).prod * (Y+1)^(hits P h).length := by
  induction P with
  | nil => simp [hits]
  | cons p t ih =>
    have hp := hP p (by simp)
    have ht := ih (fun q hq => hP q (by simp [hq]))
    by_cases hd : p ∣ h
    · have hm := matched_ratio hp hY
      simp only [hits,List.filter_cons,decide_eq_true hd,ite_true,List.length_cons,
        Nat.pow_succ,List.map_cons,List.prod_cons,jointNum,ite_eq_left hd] at ⊢
      change _ * (Y^(hits t h).length * Y) ≤ _ * ((Y+1)^(hits t h).length * (Y+1))
      calc
        _ = (p*(p-1)*Y) * ((t.map (fun p => jointNum p h)).prod * Y^(hits t h).length) := by ac_rfl
        _ ≤ (marginalNum p*(Y+1)) * ((t.map marginalNum).prod * (Y+1)^(hits t h).length) :=
          Nat.mul_le_mul hm ht
        _ = _ := by ac_rfl
    · have hm := unmatched_ratio (p:=p) (by omega)
      simp only [hits,List.filter_cons,decide_eq_false hd,Bool.false_eq_true,ite_false,
        List.map_cons,List.prod_cons,jointNum,ite_eq_right hd] at ⊢
      change _ * Y^(hits t h).length ≤ _ * (Y+1)^(hits t h).length
      calc
        _ = (p*(p-2))*((t.map (fun p => jointNum p h)).prod * Y^(hits t h).length) := by ac_rfl
        _ ≤ marginalNum p*((t.map marginalNum).prod * (Y+1)^(hits t h).length) :=
          Nat.mul_le_mul hm ht
        _ = _ := by ac_rfl

/-- Large matched exclusions must fit in the positive gap itself.
    This is the height bound underlying the moving-mask variance. -/
theorem collision_height (P : List Nat) {h Y : Nat}
    (hh : 0<h) (hnd : P.Nodup) (hp : ∀ p ∈ P, Prime p)
    (hP : ∀ p ∈ P, Y<p) :
    (Y+1)^(hits P h).length ≤ h := by
  have hnd' : (hits P h).Nodup := List.filter_sublist.nodup hnd
  have hp' : ∀ p ∈ hits P h, Prime p := fun p hm => hp p (List.mem_filter.mp hm).1
  have hd' : ∀ p ∈ hits P h, p∣h := fun p hm =>
    of_decide_eq_true (List.mem_filter.mp hm).2
  have hs : ∀ p ∈ hits P h, Y+1≤p := by
    intro p hm
    have h := hP p (List.mem_filter.mp hm).1
    omega
  exact Nat.le_trans (prod_lower hs) (Nat.le_of_dvd hh (distinct_prod_dvd hnd' hp' hd'))

/-- Finite version with an explicit integer rank cap, useful without logs. -/
theorem collision_rank (P : List Nat) {h Y K : Nat}
    (hh : 0<h) (hY : 1≤Y) (hnd : P.Nodup)
    (hp : ∀ p ∈ P, Prime p) (hP : ∀ p ∈ P, Y<p)
    (hcap : h < (Y+1)^(K+1)) :
    (hits P h).length ≤ K := by
  have ht := collision_height P hh hnd hp hP
  by_cases hle : (hits P h).length ≤ K
  · exact hle
  · have he := Nat.pow_le_pow_right (show 0<Y+1 by omega)
      (show K+1≤(hits P h).length by omega)
    omega

/-- Exact arithmetic controls; diagonal h=0 must not be fed into
    collision_height. Matched large factors are genuine divisors. -/
theorem controls :
    (allowed 7 3 10).length=6 ∧ (allowed 7 3 11).length=5 ∧
    (hits [7,11,13] 77).length=2 ∧ (hits [7,11,13] 0).length=3 ∧
    jointNum 7 77=42 ∧ jointNum 7 78=35 ∧ marginalNum 7=36 := by decide

#print axioms fixed_mask
#print axioms same_residue_iff
#print axioms allowed_count
#print axioms matched_ratio
#print axioms unmatched_ratio
#print axioms pair_product_bound
#print axioms collision_height
#print axioms collision_rank
#print axioms controls

end Erdos460.GrowingMask
