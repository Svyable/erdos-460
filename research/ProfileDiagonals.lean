import OwnerProfile

/-! Arbitrary slot differences in the actual same-endpoint owner ledger.
These finite statements do not estimate global weighted cover excess. -/
namespace Erdos460.ProfileDiagonals
open Erdos460.Acquisition Erdos460.SeedRetirement Erdos460.OwnerProfile

def distance (a b : Nat) : Nat := (a-b)+(b-a)

theorem distance_pos {a b : Nat} (h : a ≠ b) : 0 < distance a b := by
  unfold distance
  omega

theorem distance_lt {a b E : Nat} (ha : a < E) (hb : b < E) :
    distance a b < E := by
  unfold distance
  omega

theorem dvd_distance_of_mod_eq {a b q : Nat} (h : a%q=b%q) :
    q ∣ distance a b := by
  have ha := Nat.mod_add_div a q
  have hb := Nat.mod_add_div b q
  have hab : q ∣ a-b := by
    refine ⟨a/q-b/q, ?_⟩
    rw [Nat.mul_sub]
    omega
  have hba : q ∣ b-a := by
    refine ⟨b/q-a/q, ?_⟩
    rw [Nat.mul_sub]
    omega
  exact Nat.dvd_add hab hba

def leftSide (n b p r v : Nat) : Nat := p*(n%r)+b*(r-p)+p*r*v
def rightSide (n p r u : Nat) : Nat := r*(n%p)+p*r*u
def determinant (n b p r u v : Nat) : Nat :=
  distance (leftSide n b p r v) (rightSide n p r u)

/-- All shifted determinants are nonzero; no equal-slot assumption. -/
theorem shifted_sides_ne {n b p r u v : Nat}
    (hp : Prime p) (hr : Prime r) (hpr : p < r) (hb : b ≤ n)
    (hfree : ¬ p ∣ n-b) :
    leftSide n b p r v ≠ rightSide n p r u := by
  intro he
  have hbal := profile_balance (p:=p) (r:=r)
    (by have := hp.1; omega) (by omega) hb
  unfold leftSide rightSide at he
  have heq : p*r*(n/p-n/r)+p*r*v = (r-p)*(n-b)+p*r*u := by omega
  have hg : p ∣ p*r*(n/p-n/r) := by
    rw [Nat.mul_assoc]
    exact Nat.dvd_mul_right _ _
  have hv : p ∣ p*r*v := by
    rw [Nat.mul_assoc]
    exact Nat.dvd_mul_right _ _
  have hu : p ∣ p*r*u := by
    rw [Nat.mul_assoc]
    exact Nat.dvd_mul_right _ _
  have hd := Nat.dvd_sub (Nat.dvd_add hg hv) hu
  rw [heq] at hd
  have hdm : p ∣ (r-p)*(n-b) := by simpa using hd
  have hs := Nat.dvd_add (Nat.dvd_mul_right p (n-b)) hdm
  rw [← Nat.add_mul, show p+(r-p)=r by omega] at hs
  exact hfree ((prime_coprime_distinct hp hr (by omega)).dvd_of_dvd_mul_left hs)

theorem determinant_pos {n b p r u v : Nat}
    (hp : Prime p) (hr : Prime r) (hpr : p < r) (hb : b ≤ n)
    (hfree : ¬ p ∣ n-b) : 0 < determinant n b p r u v :=
  distance_pos (shifted_sides_ne hp hr hpr hb hfree)

theorem determinant_lt {n b p r u v J : Nat}
    (hp : 0 < p) (hr : 0 < r) (hu : u < J) (hv : v < J) :
    determinant n b p r u v < J*(p*r)+b*(r-p) := by
  have hA := Nat.mul_lt_mul_of_pos_left (Nat.mod_lt n hr) hp
  have hB := Nat.mul_lt_mul_of_pos_left (Nat.mod_lt n hp) hr
  rw [Nat.mul_comm r p] at hB
  have hu' := Nat.mul_le_mul_left (p*r) (show u+1 ≤ J by omega)
  have hv' := Nat.mul_le_mul_left (p*r) (show v+1 ≤ J by omega)
  simp only [Nat.mul_add,Nat.mul_one] at hu' hv'
  rw [Nat.mul_comm (p*r) J] at hu' hv'
  apply distance_lt
  · unfold leftSide
    omega
  · unfold rightSide
    omega

/-- A common blocker divides the determinant for its own slot difference. -/
theorem slot_difference_dvd {n b p r q i j u v : Nat}
    (hp : 0 < p) (hpr : p ≤ r) (hb : b ≤ n)
    (hi : i < n/p) (hj : j < n/r) (hM : q ∣ n-b)
    (hcp : q ∣ cofactor n p i) (hcr : q ∣ cofactor n r j)
    (hdiag : i+v=j+u) : q ∣ determinant n b p r u v := by
  have hbal := profile_balance (n:=n) (b:=b) hp hpr hb
  have hts := Nat.div_le_div_left hpr hp (a:=n)
  have hcpEq : p*r*cofactor n p i+p*r*i=p*r*(n/p) := by
    rw [← Nat.mul_add, show cofactor n p i+i=n/p by unfold cofactor; omega]
  have hcrEq : p*r*cofactor n r j+p*r*j=p*r*(n/r) := by
    rw [← Nat.mul_add, show cofactor n r j+j=n/r by unfold cofactor; omega]
  have hgapEq : p*r*(n/p-n/r)+p*r*(n/r)=p*r*(n/p) := by
    rw [← Nat.mul_add, show n/p-n/r+n/r=n/p by omega]
  have hdiagEq := congrArg (fun z : Nat => p*r*z) hdiag
  simp only [Nat.mul_add] at hdiagEq
  have he : p*r*cofactor n p i+rightSide n p r u =
      (r-p)*(n-b)+p*r*cofactor n r j+leftSide n b p r v := by
    unfold leftSide rightSide
    omega
  have hm := congrArg (fun z : Nat => z%q) he
  have hp0 := Nat.mod_eq_zero_of_dvd
    (Nat.dvd_mul_left_of_dvd hcp (p*r))
  have hr0 := Nat.mod_eq_zero_of_dvd
    (Nat.dvd_mul_left_of_dvd hcr (p*r))
  have hM0 := Nat.mod_eq_zero_of_dvd
    (Nat.dvd_mul_left_of_dvd hM (r-p))
  have heq : (rightSide n p r u)%q=(leftSide n b p r v)%q := by
    simpa only [Nat.add_mod,hp0,hr0,hM0,Nat.zero_add,Nat.mod_mod] using hm
  exact dvd_distance_of_mod_eq heq.symm

def resultant (n b p r : Nat) (diags : List (Nat × Nat)) : Nat :=
  (diags.map (fun d => determinant n b p r d.1 d.2)).prod

theorem dvd_product_of_mem {q a : Nat} (hqa : q ∣ a) :
    ∀ xs : List Nat, a ∈ xs → q ∣ xs.prod
  | [], hm => by simp at hm
  | x::xs, hm => by
    rcases List.mem_cons.mp hm with he | hm
    · subst x
      simpa only [List.prod_cons] using Nat.dvd_mul_right_of_dvd hqa xs.prod
    · simpa only [List.prod_cons] using
        Nat.dvd_mul_left_of_dvd (dvd_product_of_mem hqa xs hm) x

theorem product_pos :
    ∀ xs : List Nat, (∀ x ∈ xs, 0 < x) → 0 < xs.prod
  | [], _ => by simp
  | x::xs, h => by
    simpa only [List.prod_cons] using Nat.mul_pos (h x (by simp))
      (product_pos xs (fun a ha => h a (by simp [ha])))

theorem product_le_power (E : Nat) :
    ∀ xs : List Nat, (∀ x ∈ xs, x ≤ E) → xs.prod ≤ E^xs.length
  | [], _ => by simp
  | x::xs,h => by
    have ht := product_le_power E xs (fun a ha => h a (by simp [ha]))
    simpa only [List.prod_cons,List.length_cons,Nat.pow_succ,Nat.mul_comm] using
      Nat.mul_le_mul (h x (by simp)) ht

/-- Shared labels divide the product over occupied slot differences. -/
theorem same_owner_resultant_dvd {n b p r : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hb : Fresh n tau b) (hp : Prime p) (hpr : p ≤ r)
    (qs : List Nat) (hn : qs.Nodup)
    (hprime : ∀ q ∈ qs, Prime q) (howner : ∀ q ∈ qs, tau q=b)
    (diags : List (Nat × Nat))
    (hcover : ∀ q ∈ qs, ∃ i j u v, (u,v) ∈ diags ∧
      i < n/p ∧ j < n/r ∧ i+v=j+u ∧
      q ∣ cofactor n p i ∧ q ∣ cofactor n r j) :
    qs.prod ∣ resultant n b p r diags := by
  apply prime_product_dvd qs hn hprime
  intro q hq
  obtain ⟨i,j,u,v,hd,hi,hj,hdiag,hcp,hcr⟩ := hcover q hq
  have ho := howner q hq
  have hM := h.incidence q (hprime q hq)
    (by have := hb.1; omega : tau q < n)
  rw [ho] at hM
  have hdiv := slot_difference_dvd (by have := hp.1; omega)
    hpr (by have := hb.1; omega) hi hj hM hcp hcr hdiag
  apply dvd_product_of_mem hdiv
  exact List.mem_map.mpr ⟨(u,v),hd,rfl⟩

/-- The empty-profile boundary is included by a non-strict inequality. -/
theorem same_owner_diagonal_product_le {n b p r J : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hb : Fresh n tau b)
    (hp : Prime p) (hr : Prime r) (hpr : p < r) (hlate : b < tau p)
    (qs : List Nat) (hn : qs.Nodup)
    (hprime : ∀ q ∈ qs, Prime q) (howner : ∀ q ∈ qs, tau q=b)
    (diags : List (Nat × Nat))
    (hsize : ∀ d ∈ diags, d.1 < J ∧ d.2 < J)
    (hcover : ∀ q ∈ qs, ∃ i j u v, (u,v) ∈ diags ∧
      i < n/p ∧ j < n/r ∧ i+v=j+u ∧
      q ∣ cofactor n p i ∧ q ∣ cofactor n r j) :
    qs.prod ≤ (J*(p*r)+b*(r-p)-1)^diags.length := by
  have hfree := late_not_owner_dvd h hb hp hlate
  have hdiv := same_owner_resultant_dvd h hb hp (by omega)
    qs hn hprime howner diags hcover
  have hpos : 0 < resultant n b p r diags := by
    apply product_pos
    intro x hx
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp hx
    exact determinant_pos hp hr hpr (by have := hb.1; omega) hfree
  have hupper : resultant n b p r diags ≤
      (J*(p*r)+b*(r-p)-1)^diags.length := by
    unfold resultant
    have hp0 : 0 < p := by have := hp.1; omega
    have hr0 : 0 < r := by have := hr.1; omega
    have he := product_le_power (J*(p*r)+b*(r-p)-1)
      (diags.map (fun d => determinant n b p r d.1 d.2)) (by
        intro x hx
        obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hx
        have ht := determinant_lt (n:=n) (b:=b) hp0 hr0
          (hsize d hd).1 (hsize d hd).2
        omega)
    simpa only [List.length_map] using he
  exact Nat.le_trans (Nat.le_of_dvd hpos hdiv) hupper

def canonicalDiagonals (J : Nat) : List (Nat × Nat) :=
  ((List.range J).map (fun k => (k,0))) ++
    ((List.range (J-1)).map (fun k => (0,k+1)))

theorem canonical_length (J : Nat) :
    (canonicalDiagonals J).length = 2*J-1 := by
  simp only [canonicalDiagonals,List.length_append,List.length_map,List.length_range]
  omega

theorem canonical_size {J : Nat} {d : Nat × Nat}
    (hd : d ∈ canonicalDiagonals J) : d.1 < J ∧ d.2 < J := by
  rcases List.mem_append.mp hd with hd | hd
  · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hd
    have hk' := List.mem_range.mp hk
    simp only [Prod.fst,Prod.snd]
    omega
  · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hd
    have hk' := List.mem_range.mp hk
    simp only [Prod.fst,Prod.snd]
    omega

theorem canonical_covers {i j J : Nat} (hi : i < J) (hj : j < J) :
    (i-j,j-i) ∈ canonicalDiagonals J := by
  apply List.mem_append.mpr
  by_cases hij : j ≤ i
  · left
    apply List.mem_map.mpr
    refine ⟨i-j,List.mem_range.mpr (by omega),?_⟩
    have he : j-i=0 := by omega
    rw [he]
  · right
    apply List.mem_map.mpr
    refine ⟨j-i-1,List.mem_range.mpr (by omega),?_⟩
    have h1 : i-j=0 := by omega
    have h2 : j-i-1+1=j-i := by omega
    rw [h1,h2]

/-- Actual shared blockers with arbitrary slots in the same J-window. -/
theorem all_profiles_product_le {n b p r J : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hb : Fresh n tau b)
    (hp : Prime p) (hr : Prime r) (hpr : p < r) (hlate : b < tau p)
    (qs : List Nat) (hn : qs.Nodup)
    (hprime : ∀ q ∈ qs, Prime q) (howner : ∀ q ∈ qs, tau q=b)
    (slotP slotR : Nat → Nat)
    (hslot : ∀ q ∈ qs, slotP q < J ∧ slotR q < J ∧
      slotP q < n/p ∧ slotR q < n/r ∧
      q ∣ cofactor n p (slotP q) ∧ q ∣ cofactor n r (slotR q)) :
    qs.prod ≤ (J*(p*r)+b*(r-p)-1)^(2*J-1) := by
  have he := same_owner_diagonal_product_le h hb hp hr hpr hlate
    qs hn hprime howner (canonicalDiagonals J)
    (fun _ hd => canonical_size hd) (by
      intro q hq
      obtain ⟨hi,hj,hip,hjr,hcp,hcr⟩ := hslot q hq
      refine ⟨slotP q,slotR q,slotP q-slotR q,slotR q-slotP q,
        canonical_covers hi hj,hip,hjr,?_,hcp,hcr⟩
      omega)
  simpa only [canonical_length] using he

theorem all_profiles_power_le {n b p r J B : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hb : Fresh n tau b)
    (hp : Prime p) (hr : Prime r) (hpr : p < r) (hlate : b < tau p)
    (qs : List Nat) (hn : qs.Nodup)
    (hprime : ∀ q ∈ qs, Prime q) (howner : ∀ q ∈ qs, tau q=b)
    (hlarge : ∀ q ∈ qs, B ≤ q) (slotP slotR : Nat → Nat)
    (hslot : ∀ q ∈ qs, slotP q < J ∧ slotR q < J ∧
      slotP q < n/p ∧ slotR q < n/r ∧
      q ∣ cofactor n p (slotP q) ∧ q ∣ cofactor n r (slotR q)) :
    B^qs.length ≤ (J*(p*r)+b*(r-p)-1)^(2*J-1) :=
  Nat.le_trans (power_le_product B qs hlarge)
    (all_profiles_product_le h hb hp hr hpr hlate qs hn hprime howner slotP slotR hslot)

theorem mixed_profile_control :
    determinant 463 1 13 17 0 0=80 ∧
    determinant 463 1 13 17 2 0=522 ∧
    determinant 463 1 13 17 0 6=1246 ∧
    determinant 463 1 13 17 0 3=583 ∧
    ([2,3,7,11] : List Nat).prod=462 ∧
    ([80,522,1246,583] : List Nat).prod=30335215680 ∧
    462 ∣ 30335215680 ∧ 13*17+1*(17-13)<462 := by decide

theorem target_freshness_control : determinant 43 1 2 3 0 0=0 := by decide

theorem empty_profile_control :
    resultant 43 1 11 13 []=1 ∧ (145 : Nat)^0=1 := by decide

#print axioms distance_pos
#print axioms distance_lt
#print axioms dvd_distance_of_mod_eq
#print axioms shifted_sides_ne
#print axioms determinant_pos
#print axioms determinant_lt
#print axioms slot_difference_dvd
#print axioms dvd_product_of_mem
#print axioms product_pos
#print axioms product_le_power
#print axioms same_owner_resultant_dvd
#print axioms same_owner_diagonal_product_le
#print axioms canonical_length
#print axioms canonical_size
#print axioms canonical_covers
#print axioms all_profiles_product_le
#print axioms all_profiles_power_le
#print axioms mixed_profile_control
#print axioms target_freshness_control
#print axioms empty_profile_control
end Erdos460.ProfileDiagonals
