import ResidualHyperbola

set_option autoImplicit false
set_option warningAsError true

namespace Erdos460.ResidualCompression
open Erdos460.ResidualHyperbola

variable {n q J Z : Nat} {tau : Nat → Nat}

/-- Equal residues on distinct integer targets imply at least one full
modulus of separation. This is exact, including H=1. -/
theorem residue_gap {p r H : Nat} (hp : p<r) (hm : p%H=r%H) :
    H≤r-p := by
  have h1 := Nat.mod_add_div p H
  have h2 := Nat.mod_add_div r H
  have hquot : p/H<r/H := by
    by_cases he : p/H<r/H
    · exact he
    · have hh := Nat.mul_le_mul_left H (show r/H≤p/H by omega)
      omega
  have hh := Nat.mul_le_mul_left H (show p/H+1≤r/H by omega)
  rw [Nat.mul_add,Nat.mul_one] at hh
  omega

/-- Same residual, same residue class is impossible if either the
height criterion OR the direct spacing criterion holds. B is an
explicit lower bound on the residual, not on its prime factors. -/
theorem equal_residue_forbidden (x y : Row n tau q J Z) {U H B : Nat}
    (hp : x.p<y.p) (hx : x.p≤U) (hy : y.p≤U)
    (ht : x.t=y.t) (hm : x.p%H=y.p%H) (hB : B≤x.t)
    (hcap : J*U*U≤H*n ∨ J*U≤H*(q*B)) : False := by
  have hg := residue_gap hp hm
  rcases hcap with hh | hs
  · have hj := Nat.mul_le_mul_right y.p (Nat.mul_le_mul_left J hx)
    have hj' := Nat.mul_le_mul_left (J*U) hy
    have hn := Nat.mul_le_mul_right n hg
    have hi := inversion_height x y hp (by omega)
    omega
  · have hj := Nat.mul_le_mul_left J hx
    have hq := Nat.mul_le_mul_left q hB
    have hq' := Nat.mul_le_mul_left H hq
    have hm' := Nat.mul_le_mul_right (q*x.t) hg
    have hi := equal_residual_gap x y hp ht
    omega

private theorem scaled_digits_unique {H a b i j : Nat}
    (hi : i<H) (hj : j<H) (he : H*a+i=H*b+j) :
    a=b ∧ i=j := by
  have hab : a=b := by
    by_cases hlt : a<b
    · have hh := Nat.mul_le_mul_left H (show a+1≤b by omega)
      rw [Nat.mul_add,Nat.mul_one] at hh
      omega
    · by_cases hgt : b<a
      · have hh := Nat.mul_le_mul_left H (show b+1≤a by omega)
        rw [Nat.mul_add,Nat.mul_one] at hh
        omega
      · omega
  rw [hab] at he
  exact ⟨hab,by omega⟩

/-- Two separate tariffs: unit residuals use H1 residue slots; each
possible nonunit rough residual uses H2 slots. The latter can be
smaller because every nonunit residual exceeds Z. -/
def tierKey (H1 H2 : Nat) (x : Row n tau q J Z) : Nat :=
  if x.t=1 then x.p%H1 else H1+H2*(x.t-(Z+1))+x.p%H2

theorem tier_key_lt {H1 H2 T : Nat} (x : Row n tau q J Z)
    (h1 : 0<H1) (h2 : 0<H2) (hT : x.t≤T) :
    tierKey H1 H2 x < H1+H2*(T-Z) := by
  by_cases ht : x.t=1
  · simp only [tierKey,ite_eq_left ht]
    have hm := Nat.mod_lt x.p h1
    omega
  · have hr := rough_jump x (by have := x.tpos; omega)
    have hcode : x.t-(Z+1)+1≤T-Z := by omega
    have hh := Nat.mul_le_mul_left H2 hcode
    rw [Nat.mul_add,Nat.mul_one] at hh
    have hm := Nat.mod_lt x.p h2
    simp only [tierKey,ite_eq_right ht]
    omega

/-- Target keys are distinct even in a block above the square-height
range. Retain the exact arithmetic alternatives for each tier. -/
theorem tier_key_ne {H1 H2 U : Nat} (x y : Row n tau q J Z)
    (h1 : 0<H1) (h2 : 0<H2) (hxU : x.p≤U) (hyU : y.p≤U)
    (hp : x.p<y.p)
    (hc1 : J*U*U≤H1*n ∨ J*U≤H1*(q*1))
    (hc2 : J*U*U≤H2*n ∨ J*U≤H2*(q*(Z+1))) :
    tierKey H1 H2 x ≠ tierKey H1 H2 y := by
  intro he
  by_cases hx : x.t=1
  · by_cases hy : y.t=1
    · have hm : x.p%H1=y.p%H1 := by simpa only [tierKey,ite_eq_left hx,ite_eq_left hy] using he
      exact equal_residue_forbidden x y hp hxU hyU (hx.trans hy.symm) hm
        (show 1≤x.t by omega) hc1
    · simp only [tierKey,ite_eq_left hx,ite_eq_right hy] at he
      have hm := Nat.mod_lt x.p h1
      omega
  · by_cases hy : y.t=1
    · simp only [tierKey,ite_eq_right hx,ite_eq_left hy] at he
      have hm := Nat.mod_lt y.p h1
      omega
    · simp only [tierKey,ite_eq_right hx,ite_eq_right hy] at he
      have hh : H2*(x.t-(Z+1))+x.p%H2 =
          H2*(y.t-(Z+1))+y.p%H2 := by omega
      obtain ⟨hc,hm⟩ := scaled_digits_unique (Nat.mod_lt x.p h2)
        (Nat.mod_lt y.p h2) hh
      have hrx := rough_jump x (by have := x.tpos; omega)
      have hry := rough_jump y (by have := y.tpos; omega)
      have ht : x.t=y.t := by omega
      exact equal_residue_forbidden x y hp hxU hyU ht hm
        (show Z+1≤x.t by omega) hc2

/-- Explicit finite pigeonhole: a duplicate-free list included in
another list has no greater length. The larger list need not be
duplicate-free. -/
theorem nodup_subset_length {A B : List Nat} (hA : A.Nodup)
    (h : ∀ a∈A, a∈B) : A.length≤B.length := by
  induction A generalizing B with
  | nil => simp
  | cons a A ih =>
    have hn := List.nodup_cons.mp hA
    have ha : a∈B := h a (by simp)
    have hh : ∀ z∈A, z∈B.erase a := by
      intro z hz
      have hne : z≠a := by
        intro he
        subst z
        exact hn.1 hz
      exact (List.mem_erase_of_ne hne).mpr (h z (by simp [hz]))
    have hl := ih hn.2 hh
    have hs := List.length_erase_of_mem ha
    have hb := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

/-- The key range is an actual finite inventory. Each target in the
sorted family is counted once. No artificial independent capacity
is assigned to labels sharing an owner. -/
theorem two_tier_capacity {H1 H2 U T : Nat}
    {L : List (Row n tau q J Z)}
    (h1 : 0<H1) (h2 : 0<H2)
    (horder : L.Pairwise (fun x y => x.p<y.p))
    (hU : ∀ x∈L, x.p≤U) (hT : ∀ x∈L, x.t≤T)
    (hc1 : J*U*U≤H1*n ∨ J*U≤H1*(q*1))
    (hc2 : J*U*U≤H2*n ∨ J*U≤H2*(q*(Z+1))) :
    L.length≤H1+H2*(T-Z) := by
  have hnd : (L.map (tierKey H1 H2)).Nodup := by
    change (L.map (tierKey H1 H2)).Pairwise (fun a b => a≠b)
    rw [List.pairwise_map]
    apply horder.imp_of_mem
    intro x y hx hy hp
    exact tier_key_ne x y h1 h2 (hU x hx) (hU y hy) hp hc1 hc2
  have hs : ∀ a∈L.map (tierKey H1 H2), a∈List.range (H1+H2*(T-Z)) := by
    intro a ha
    obtain ⟨x,hx,he⟩ := List.mem_map.mp ha
    rw [← he]
    exact List.mem_range.mpr (tier_key_lt x h1 h2 (hT x hx))
  have hl := nodup_subset_length hnd hs
  simpa only [List.length_map,List.length_range] using hl

/-- Actual endpoint cap with the exact owner-trimmed residual ceiling.
This is valid above and below the square-height transition. -/
theorem actual_two_tier_capacity {H1 H2 P U : Nat}
    {L : List (Row n tau q J Z)}
    (hP0 : 0<P) (hq0 : 0<q) (h1 : 0<H1) (h2 : 0<H2)
    (horder : L.Pairwise (fun x y => x.p<y.p))
    (hband : ∀ x∈L, P≤x.p ∧ x.p≤U)
    (hc1 : J*U*U≤H1*n ∨ J*U≤H1*(q*1))
    (hc2 : J*U*U≤H2*n ∨ J*U≤H2*(q*(Z+1))) :
    L.length≤H1+H2*((n-tau q-1)/(P*q)-Z) := by
  apply two_tier_capacity h1 h2 horder (fun x hx => (hband x hx).2) ?_ hc1 hc2
  intro x hx
  apply (Nat.le_div_iff_mul_le (Nat.mul_pos hP0 hq0)).mpr
  have hc := residual_ceiling x (hband x hx).1
  rw [Nat.mul_comm x.t (P*q)]
  omega

/-- Above the unit threshold a heavy fibre is impossible whenever its
degree cutoff is at least the unit-tier residue tariff. -/
theorem unit_tier_retirement {H1 H2 P U K : Nat}
    {L : List (Row n tau q J Z)}
    (hZ : 1≤Z) (_hP0 : 0<P) (_hq0 : 0<q) (h1 : 0<H1) (h2 : 0<H2)
    (horder : L.Pairwise (fun x y => x.p<y.p))
    (hband : ∀ x∈L, P≤x.p ∧ x.p≤U)
    (hc1 : J*U*U≤H1*n ∨ J*U≤H1*(q*1))
    (hc2 : J*U*U≤H2*n ∨ J*U≤H2*(q*(Z+1)))
    (hn : n≤P*q*(Z+1)+tau q) (hK : H1≤K) :
    L.length≤K := by
  have hT : ∀ x∈L, x.t≤1 := by
    intro x hx
    exact Nat.le_of_eq (forced_unit_residual x (hband x hx).1 hn)
  have hcap := two_tier_capacity h1 h2 horder
    (fun x hx => (hband x hx).2) hT hc1 hc2
  have hz : 1-Z=0 := by omega
  rw [hz,Nat.mul_zero,Nat.add_zero] at hcap
  exact hcap.trans hK

#print axioms residue_gap
#print axioms equal_residue_forbidden
#print axioms tier_key_lt
#print axioms tier_key_ne
#print axioms nodup_subset_length
#print axioms two_tier_capacity
#print axioms actual_two_tier_capacity
#print axioms unit_tier_retirement

end Erdos460.ResidualCompression
