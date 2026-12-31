import AcquisitionFixedPoint

set_option autoImplicit false
set_option warningAsError true

namespace Erdos460.ResidualHyperbola
open Erdos460.Acquisition

/-- Exact carrier geometry, before imposing target freshness. The strict
owner inequality trims the upper endpoint by b+1, not by b. -/
theorem carrier_iff {n b q J p t : Nat}
    (hp : 0 < p) (hq : 0 < q) (ht : 0 < t) :
    (∃ d : Nat, b < d ∧ d < J*p ∧ p*q*t+d=n) ↔
    n/(q*t+J)<p ∧ p≤(n-b-1)/(q*t) := by
  have hqt : 0 < q*t := Nat.mul_pos hq ht
  have hprod : 0 < p*(q*t) := Nat.mul_pos hp hqt
  constructor
  · rintro ⟨d,hbd,hdJ,he⟩
    have he' : p*(q*t)+d=n := by simpa only [Nat.mul_assoc] using he
    constructor
    · apply (Nat.div_lt_iff_lt_mul (by omega : 0 < q*t+J)).mpr
      rw [Nat.mul_add, Nat.mul_comm p J]
      omega
    · apply (Nat.le_div_iff_mul_le hqt).mpr
      omega
  · rintro ⟨hl,hu⟩
    have hupper := (Nat.le_div_iff_mul_le hqt).mp hu
    have hlower := (Nat.div_lt_iff_lt_mul (by omega : 0 < q*t+J)).mp hl
    rw [Nat.mul_add, Nat.mul_comm p J] at hlower
    let d := n-p*(q*t)
    refine ⟨d,?_,?_,?_⟩
    · dsimp [d]
      omega
    · dsimp [d]
      omega
    · rw [Nat.mul_assoc]
      dsimp [d]
      omega

/-- A row with a genuine prior positive blocker and an unacquired
target prime. The residual t is the cofactor after removing both p,q.
The hit window is the entire range of J quotient slots. -/
structure Row (n : Nat) (tau : Nat → Nat) (q J Z : Nat) where
  p : Nat
  d : Nat
  t : Nat
  prime_p : Prime p
  prime_q : Prime q
  target_large : Z < p
  blocker_large : Z < q
  positive_owner : 0 < tau q
  prior : tau q < d
  pending : d < tau p
  strict : d < n
  tpos : 0 < t
  hit : p*q*t+d=n
  width : d < J*p
  rough : ∀ r, Prime r → r ∣ t → Z < r

variable {n q J Z : Nat} {tau : Nat → Nat}

/-- Adapter from the actual acquisition ledger and a positive rough
cofactor c at an existing delayed hit. No new legal edges are assumed. -/
theorem of_actual_hit (h : Ledger n tau) {p d c : Nat}
    (hp : Prime p) (hq : Prime q) (hpZ : Z < p) (hqZ : Z < q)
    (howner : 0 < tau q) (hprior : tau q < d) (hpending : d < tau p)
    (hc : 0 < c) (hfactor : p*c+d=n) (hwidth : d < J*p)
    (hdiv : q ∣ c) (hrough : ∀ r, Prime r → r ∣ c → Z < r) :
    ∃ x : Row n tau q J Z, x.p=p ∧ x.d=d ∧ q*x.t=c := by
  obtain ⟨t,he⟩ := hdiv
  have ht : 0 < t := by
    by_cases hz : t=0
    · subst t
      simp at he
      omega
    · omega
  have hhit : p*q*t+d=n := by
    rw [Nat.mul_assoc,← he]
    exact hfactor
  have hs := h.bounded p
  let x : Row n tau q J Z :=
    ⟨p,d,t,hp,hq,hpZ,hqZ,howner,hprior,hpending,by omega,ht,hhit,hwidth,
      fun r hr hd => hrough r hr (by rw [he]; exact Nat.dvd_mul_left_of_dvd hd q)⟩
  exact ⟨x,rfl,rfl,he.symm⟩

/-- The chronology in a Row really forces rejection in every actual
ledger. We do not count an arithmetic carrier as a legal edge. -/
theorem row_rejected (x : Row n tau q J Z) : ¬ Fresh n tau x.d := by
  intro hf
  have he : n-x.d=x.p*q*x.t := by have := x.hit; omega
  have hd : q ∣ n-x.d := by
    rw [he]
    exact ⟨x.p*x.t, by ac_rfl⟩
  have hh := hf.2 q x.prime_q hd
  have hp := x.prior
  omega

/-- Recover the owner's actual mark and the target's distinctness. -/
theorem owner_incidence (h : Ledger n tau) (x : Row n tau q J Z) :
    q ∣ n-tau q ∧ q ≠ x.p := by
  have hd := x.strict
  have hb := x.prior
  refine ⟨h.incidence q x.prime_q (by omega),?_⟩
  intro he
  have hf := x.pending
  rw [← he] at hf
  omega

theorem row_interval (x : Row n tau q J Z) :
    n/(q*x.t+J)<x.p ∧ x.p≤(n-tau q-1)/(q*x.t) :=
  (carrier_iff (by have := x.prime_p.1; omega)
    (by have := x.prime_q.1; omega) x.tpos).mp
    ⟨x.d,x.prior,x.width,x.hit⟩

/-- Residuals are either 1 or strictly beyond the roughness cutoff. -/
theorem rough_jump (x : Row n tau q J Z) (ht : 1 < x.t) : Z < x.t := by
  obtain ⟨r,hr,hd⟩ := prime_factor ht
  exact Nat.lt_of_lt_of_le (x.rough r hr hd) (Nat.le_of_dvd x.tpos hd)

/-- The hyperbola inversion forces a height inequality with the exact
target gap, not merely the square of the larger target. -/
theorem inversion_height (x y : Row n tau q J Z)
    (hp : x.p < y.p) (ht : x.t ≤ y.t) :
    (y.p-x.p)*n < J*x.p*y.p := by
  have hx : y.p*n = y.p*(x.p*q*x.t)+y.p*x.d := by
    calc
      y.p*n = y.p*(x.p*q*x.t+x.d) := congrArg (fun v => y.p*v) x.hit.symm
      _ = _ := Nat.mul_add _ _ _
  have hy : x.p*n = x.p*(y.p*q*y.t)+x.p*y.d := by
    calc
      x.p*n = x.p*(y.p*q*y.t+y.d) := congrArg (fun v => x.p*v) y.hit.symm
      _ = _ := Nat.mul_add _ _ _
  have hm : y.p*(x.p*q*x.t) ≤ x.p*(y.p*q*y.t) := by
    calc
      y.p*(x.p*q*x.t) = (x.p*y.p*q)*x.t := by ac_rfl
      _ ≤ (x.p*y.p*q)*y.t := Nat.mul_le_mul_left _ ht
      _ = x.p*(y.p*q*y.t) := by ac_rfl
  have hpy : 0 < y.p := by have := y.prime_p.1; omega
  have hw := Nat.mul_lt_mul_of_pos_left x.width hpy
  have he : y.p*(J*x.p)=J*x.p*y.p := by ac_rfl
  rw [he] at hw
  have hsplit : (y.p-x.p)*n+x.p*n=y.p*n := by
    rw [← Nat.add_mul,Nat.sub_add_cancel (Nat.le_of_lt hp)]
  omega

/-- A sharp sufficient height test rules out every residual inversion. -/
theorem descending_of_height (x y : Row n tau q J Z)
    (hp : x.p < y.p) (hheight : J*x.p*y.p ≤ (y.p-x.p)*n) :
    y.t < x.t := by
  by_cases he : y.t < x.t
  · exact he
  · have hh := inversion_height x y hp (by omega)
    omega

/-- Simpler block-wide sufficient condition. -/
theorem descending_of_square_height (x y : Row n tau q J Z)
    (hp : x.p < y.p) (hheight : J*y.p*y.p ≤ n) : y.t < x.t := by
  apply descending_of_height x y hp
  have hleft := Nat.mul_le_mul_right y.p (Nat.mul_le_mul_left J (Nat.le_of_lt hp))
  have hright := Nat.mul_le_mul_right n (show 1 ≤ y.p-x.p by omega)
  rw [Nat.one_mul] at hright
  omega

/-- Outside the low-target range, equal residuals still force a sharp
spacing restriction on targets. This does not require any height bound. -/
theorem equal_residual_gap (x y : Row n tau q J Z)
    (hp : x.p < y.p) (ht : x.t=y.t) :
    (y.p-x.p)*(q*x.t) < J*x.p := by
  have hx : x.p*(q*x.t)+x.d=n := by simpa only [Nat.mul_assoc] using x.hit
  have hy : y.p*(q*x.t)+y.d=n := by
    rw [ht]
    exact by simpa only [Nat.mul_assoc] using y.hit
  have hs : (y.p-x.p)*(q*x.t)+x.p*(q*x.t)=y.p*(q*x.t) := by
    rw [← Nat.add_mul,Nat.sub_add_cancel (Nat.le_of_lt hp)]
  have hw := x.width
  omega

/-- At a fixed target, a blocker q at least as large as the slot width
cannot be reused at a second slot. Retain both hit and residual identity. -/
theorem target_unique (x y : Row n tau q J Z)
    (hJ : J ≤ q) (hp : x.p=y.p) : x.t=y.t ∧ x.d=y.d := by
  have hx := x.hit
  have hy := y.hit
  have hwx := x.width
  have hwy := y.width
  rw [← hp] at hy hwy
  have hqcap : J*x.p ≤ x.p*q := by
    simpa only [Nat.mul_comm] using Nat.mul_le_mul_right x.p hJ
  have hts : x.t=y.t := by
    by_cases hlt : x.t<y.t
    · have hm := Nat.mul_le_mul_left (x.p*q) (show x.t+1≤y.t by omega)
      rw [Nat.mul_add,Nat.mul_one] at hm
      omega
    · by_cases hgt : y.t<x.t
      · have hm := Nat.mul_le_mul_left (x.p*q) (show y.t+1≤x.t by omega)
        rw [Nat.mul_add,Nat.mul_one] at hm
        omega
      · omega
  rw [hts] at hx
  exact ⟨hts,by omega⟩

theorem residual_ceiling (x : Row n tau q J Z) {P : Nat} (hP : P≤x.p) :
    P*q*x.t+tau q<n := by
  have hmul := Nat.mul_le_mul_right x.t (Nat.mul_le_mul_right q hP)
  have he := x.hit
  have hb := x.prior
  omega

/-- On a small-enough target block, sorting distinct targets forces
strict descent of the entire residual list. -/
theorem ordered_residuals {L : List (Row n tau q J Z)}
    (horder : L.Pairwise (fun x y => x.p<y.p))
    (hheight : ∀ x∈L, J*x.p*x.p≤n) :
    L.Pairwise (fun x y => y.t<x.t) := by
  apply horder.imp_of_mem
  intro x y _ hy hp
  exact descending_of_square_height x y hp (hheight y hy)

/-- A list of at least two distinct descending rough residuals cannot
fit below Z + (number of residuals - 1). The possible unit is counted
once, so the boundary is exact even when t=1 occurs. -/
theorem rough_rank_lower {x : Row n tau q J Z}
    {L : List (Row n tau q J Z)} (hne : L≠[])
    (horder : (x::L).Pairwise (fun u v => v.t<u.t)) :
    Z+L.length≤x.t := by
  induction L generalizing x with
  | nil => exact False.elim (hne rfl)
  | cons y ys ih =>
    have hh := List.pairwise_cons.mp horder
    have hy : y.t<x.t := hh.1 y (by simp)
    by_cases he : ys=[]
    · subst ys
      have ht : 1<x.t := by have := y.tpos; omega
      have hz := rough_jump x ht
      simp only [List.length_cons,List.length_nil]
      omega
    · have ht := ih (x:=y) he hh.2
      simp only [List.length_cons]
      omega

/-- INVERSE HEAVY-LABEL BOUND. K=1+L.length distinct actual targets
in [P,U], all satisfying J*p^2<=n, imply
P*q*(Z+K-1)+tau(q)<n. No averaging, owner injectivity or separate
endpoint is used. The selected owner's positive cost remains shared. -/
theorem heavy_label_height {P : Nat} {x : Row n tau q J Z}
    {L : List (Row n tau q J Z)} (hne : L≠[])
    (hP : P≤x.p)
    (horder : (x::L).Pairwise (fun u v => u.p<v.p))
    (hheight : ∀ y∈x::L, J*y.p*y.p≤n) :
    P*q*(Z+L.length)+tau q<n := by
  have hr := rough_rank_lower hne (ordered_residuals horder hheight)
  have hc := residual_ceiling x hP
  have hm := Nat.mul_le_mul_left (P*q) hr
  omega

/-- Large labels have no nonunit residual in the narrow upper band.
The strict owner offset makes equality at the threshold impossible. -/
theorem forced_unit_residual (x : Row n tau q J Z) {P : Nat}
    (hP : P≤x.p) (hcap : n≤P*q*(Z+1)+tau q) : x.t=1 := by
  by_cases he : x.t=1
  · exact he
  · have ht : 1<x.t := by have := x.tpos; omega
    have hz := rough_jump x ht
    have hm := Nat.mul_le_mul_left (P*q) (show Z+1≤x.t by omega)
    have hc := residual_ceiling x hP
    omega

theorem high_band_no_pair {P : Nat} (x y : Row n tau q J Z)
    (hx : P≤x.p) (hy : P≤y.p) (hp : x.p<y.p)
    (hheight : J*y.p*y.p≤n) (hcap : n≤P*q*(Z+1)+tau q) : False := by
  have hxt := forced_unit_residual x hx hcap
  have hyt := forced_unit_residual y hy hcap
  have hd := descending_of_square_height x y hp hheight
  omega

-- Concrete arithmetic boundary controls (actual histories are independently
-- verified by replay.py; these checks do not assert arbitrary tau is actual).
theorem carrier_boundary :
    (∃ d : Nat, 1<d ∧ d<3*7 ∧ 7*3*1+d=40) ∧
    ¬ (∃ d : Nat, 19<d ∧ d<3*7 ∧ 7*3*1+d=40) := by
  constructor
  · exact ⟨19,by decide,by decide,by decide⟩
  · rintro ⟨d,h1,h2,h3⟩
    omega

theorem height_hypothesis_needed :
    7*3*1+19=40 ∧ 11*3*1+7=40 ∧
    19<3*7 ∧ 7<3*11 ∧ (11-7)*40<3*7*11 ∧
    ¬ (3*11*11≤40) := by decide

theorem distinct_residual_control :
    5*3*13+4=199 ∧ 7*3*9+10=199 ∧
    4<2*5 ∧ 10<2*7 ∧ 2*7*7≤199 ∧ 9<13 := by decide

#print axioms carrier_iff
#print axioms of_actual_hit
#print axioms row_rejected
#print axioms owner_incidence
#print axioms row_interval
#print axioms rough_jump
#print axioms inversion_height
#print axioms descending_of_height
#print axioms descending_of_square_height
#print axioms equal_residual_gap
#print axioms target_unique
#print axioms residual_ceiling
#print axioms ordered_residuals
#print axioms rough_rank_lower
#print axioms heavy_label_height
#print axioms forced_unit_residual
#print axioms high_band_no_pair
#print axioms carrier_boundary
#print axioms height_hypothesis_needed
#print axioms distinct_residual_control

end Erdos460.ResidualHyperbola
