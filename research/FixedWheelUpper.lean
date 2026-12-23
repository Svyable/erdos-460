/-
Copyright 2026 Sven Hardy Benson.
Released under the MIT license as described in the file LICENSE.
-/
import research.MovingLateMass
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Totient
open Finset
namespace Erdos460.MovingLate
open Erdos460.Acquisition
noncomputable section
open Classical

def positiveSelected (n : ℕ) : Finset ℕ := (Ioo 0 n).filter (selected n)
def recipMass (A : Finset ℕ) : ℝ := ∑ a∈A,1/(a:ℝ)

lemma recipMass_le_card {A : Finset ℕ} (hA : ∀ a∈A,0<a) :
    recipMass A≤A.card := by
  unfold recipMass
  calc _ ≤ ∑ _a∈A,(1:ℝ) := by
          apply sum_le_sum
          intro a ha
          exact (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) (by exact_mod_cast hA a ha)).trans_eq (by norm_num)
       _ = _ := by simp

lemma positiveSelected_bounds {n a : ℕ} (ha : a∈positiveSelected n) :
    0<a ∧ a<n ∧ selected n a := by
  obtain ⟨h,hs⟩ := mem_filter.mp ha
  exact ⟨(mem_Ioo.mp h).1,(mem_Ioo.mp h).2,hs⟩

def usedBy (n p : ℕ) : Finset ℕ :=
  (positiveSelected n).filter (fun a=>p∣n-a)

lemma usedBy_card {n p : ℕ} (hp : Nat.Prime p) : (usedBy n p).card≤1 := by
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨ha,had⟩ := mem_filter.mp ha
  obtain ⟨hb,hbd⟩ := mem_filter.mp hb
  by_contra hne
  have hc := greedy_pairwise (selected_greedy n) (positiveSelected_bounds ha).2.2
    (positiveSelected_bounds hb).2.2 hne
  exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt had hbd hc

def wheel (P : Finset ℕ) := ∏ p∈P,p
def wheelUnits (D : ℕ) := (range D).filter (fun r=>Nat.Coprime r D)

lemma wheel_pos (P : Finset ℕ) (hP : ∀ p∈P,Nat.Prime p) : 0<wheel P :=
  prod_pos (fun p hp=>(hP p hp).pos)

lemma wheel_good (P : Finset ℕ) (hP : ∀ p∈P,Nat.Prime p) (m : ℕ)
    (h : ∀ p∈P,¬p∣m) : Nat.Coprime m (wheel P) := by
  apply Nat.coprime_prod_right_iff.mpr
  intro p hp
  exact ((hP p hp).coprime_iff_not_dvd.mpr (h p hp)).symm

lemma coprime_mod_wheel {m D : ℕ} (h : Nat.Coprime m D) :
    Nat.Coprime (m%D) D := by
  rw [Nat.coprime_iff_gcd_eq_one] at *
  rw [← Nat.gcd_rec D m]
  simpa only [Nat.gcd_comm D m] using h

def tailOf (n D : ℕ) (A : Finset ℕ) :=
  A.filter (fun a=>D≤a ∧ a<n ∧ Nat.Coprime (n-a) D)

lemma tail_inj {n D : ℕ} {A : Finset ℕ} (_hD : 0<D) :
    Set.InjOn (fun a=> (a/D,(n-a)%D)) (↑(tailOf n D A) : Set ℕ) := by
  intro a ha b hb he
  have he1 := congrArg Prod.fst he
  have he2 := congrArg Prod.snd he
  have han : a≤n := (mem_filter.mp ha).2.2.1.le
  have hbn : b≤n := (mem_filter.mp hb).2.2.1.le
  have hmod : n-a ≡ n-b [MOD D] := he2
  have hm := (Nat.ModEq.refl n).sub (Nat.sub_le n a) (Nat.sub_le n b) hmod
  rw [show n-(n-a)=a by omega,show n-(n-b)=b by omega] at hm
  have h1 := Nat.mod_add_div a D
  have h2 := Nat.mod_add_div b D
  change a/D=b/D at he1
  change a%D=b%D at hm
  rw [he1,hm] at h1
  omega

/-- Periodic wheel bound on the genuine selected tail. First coordinate is
the reciprocal block, second coordinate is a reduced residue. -/
theorem tail_weight_le (n D : ℕ) (A : Finset ℕ) (hD : 0<D) :
    recipMass (tailOf n D A)≤(wheelUnits D).card*(∑ j∈Icc 1 n,1/((D:ℝ)*(j:ℝ))) := by
  let T := tailOf n D A
  let f := fun a : ℕ => (a/D,(n-a)%D)
  let w := fun xy : ℕ×ℕ => 1/((D:ℝ)*(xy.1:ℝ))
  have hinj := tail_inj (n:=n) (D:=D) (A:=A) hD
  have hsub : T.image f⊆(Icc 1 n)×ˢwheelUnits D := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    have hDa := (mem_filter.mp ha).2.1
    have han := (mem_filter.mp ha).2.2.1
    have hcop := (mem_filter.mp ha).2.2.2
    apply mem_product.mpr
    constructor
    · apply mem_Icc.mpr
      exact ⟨Nat.div_pos hDa hD,(Nat.div_le_self a D).trans han.le⟩
    · exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hD),coprime_mod_wheel hcop⟩
  calc
    recipMass T ≤ ∑ x∈T.image f,w x := by
      rw [sum_image hinj]
      apply sum_le_sum
      intro a ha
      have hDa := (mem_filter.mp ha).2.1
      have hpos : 0<a/D := Nat.div_pos hDa hD
      apply one_div_le_one_div_of_le (by positivity : 0<(D:ℝ)*((a/D:ℕ):ℝ))
      exact_mod_cast (show D*(a/D)≤a by rw [mul_comm]; exact Nat.div_mul_le_self _ _)
    _ ≤ ∑ x∈(Icc 1 n)×ˢwheelUnits D,w x :=
      sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
    _ = _ := by
      rw [sum_product]
      simp only [w,sum_const,nsmul_eq_mul]
      rw [← Finset.mul_sum]

/-- Uniform upper invoice: selected marks using one of the fixed prime
labels pay at most one each. All other marks obey the fixed wheel, with
a bounded head and reduced residue density on every tail block. -/
theorem full_fixed_wheel_upper (n : ℕ) (P : Finset ℕ) (hP : ∀ p∈P,Nat.Prime p) :
    recipMass (positiveSelected n)≤P.card+wheel P+
      (wheelUnits (wheel P)).card*(∑ j∈Icc 1 n,1/((wheel P:ℝ)*(j:ℝ))) := by
  let D := wheel P
  let S := positiveSelected n
  let Bad := P.biUnion (usedBy n)
  let Short := S.filter (fun a=>a<D)
  let T := tailOf n D S
  have hD : 0<D := wheel_pos P hP
  have hbad : Bad.card≤P.card := by
    calc Bad.card≤∑ p∈P,(usedBy n p).card := card_biUnion_le
         _≤∑ _p∈P,1 := sum_le_sum (fun p hp=>usedBy_card (hP p hp))
         _=P.card := by simp
  have hshort : Short.card≤D := by
    have hsub : Short⊆range D := by intro a ha; exact mem_range.mpr (mem_filter.mp ha).2
    exact (card_le_card hsub).trans_eq (card_range D)
  have hbadpos : ∀ a∈Bad,0<a := by
    intro a ha
    obtain ⟨p,_,h⟩ := mem_biUnion.mp ha
    exact (positiveSelected_bounds (mem_filter.mp h).1).1
  have hshortpos : ∀ a∈Short,0<a := fun a ha=>(positiveSelected_bounds (mem_filter.mp ha).1).1
  have hsub : S⊆(Bad∪Short)∪T := by
    intro a ha
    by_cases hb : a∈Bad
    · exact mem_union_left _ (mem_union_left _ hb)
    by_cases hshort : a<D
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨ha,hshort⟩))
    · have hcop := wheel_good P hP (n-a) (by
        intro p hp hd
        exact hb (mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨ha,hd⟩⟩))
      exact mem_union_right _ (mem_filter.mpr ⟨ha,by omega,(positiveSelected_bounds ha).2.1,hcop⟩)
  have hunion (X Y : Finset ℕ) : recipMass (X∪Y)≤recipMass X+recipMass Y := by
    have he : recipMass (X∪Y)+recipMass (X∩Y)=recipMass X+recipMass Y := by
      unfold recipMass; exact sum_union_inter
    have h0 : 0≤recipMass (X∩Y) := by unfold recipMass; positivity
    linarith
  have hsum := sum_le_sum_of_subset_of_nonneg hsub (f:=fun a : ℕ=>1/(a:ℝ)) (by intros; positivity)
  change recipMass S≤recipMass ((Bad∪Short)∪T) at hsum
  have hb : recipMass Bad≤(P.card:ℝ) := (recipMass_le_card hbadpos).trans (by exact_mod_cast hbad)
  have hs : recipMass Short≤(D:ℝ) := (recipMass_le_card hshortpos).trans (by exact_mod_cast hshort)
  have ht := tail_weight_le n D S hD
  change recipMass S≤(P.card:ℝ)+(D:ℝ)+_ 
  linarith [hunion (Bad∪Short) T,hunion Bad Short]

#print axioms full_fixed_wheel_upper
#print axioms tail_weight_le
end
end Erdos460.MovingLate
