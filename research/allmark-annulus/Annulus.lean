import Transport
import AcquisitionFixedPoint

/-! All-mark annulus: finite bridge to the two-variable row estimate.
The underlying greedy convention is the strict positive-offset model of
Transport; no sieve or asymptotic claim is encoded as a theorem. -/
namespace Erdos460AllMarkAnnulus
open Erdos460UpperTransport

def Relaxed (n G a : Nat) : Prop :=
  ∀ d : Nat, 2 ≤ d → d ∣ n-a → a < G*d

def Near (n F G a : Nat) : Prop :=
  Relaxed n G a ∧ ¬ Deep (n-a) (F*a)

def Least (m p : Nat) : Prop :=
  2 ≤ p ∧ p ∣ m ∧ ∀ d, 2 ≤ d → d ∣ m → p ≤ d

theorem exists_least (P : Nat → Prop) (h : ∃ a, P a) :
    ∃ a, P a ∧ ∀ b, P b → a ≤ b := by
  obtain ⟨k,hk⟩ := h
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hex : ∃ j, j < k ∧ P j
    · obtain ⟨j,hj,hp⟩ := hex
      exact ih j hj hp
    · refine ⟨k,hk,?_⟩
      intro j hj
      by_cases h : k ≤ j
      · exact h
      · exact False.elim (hex ⟨j,by omega,hj⟩)

theorem least_exists {m : Nat} (hm : 1 < m) :
    ∃ p, Least m p := by
  obtain ⟨p,hp,hmin⟩ := exists_least
    (fun d => 2 ≤ d ∧ d ∣ m) ⟨m,by omega,Nat.dvd_refl m⟩
  exact ⟨p,hp.1,hp.2,fun d hd hdiv => hmin d ⟨hd,hdiv⟩⟩

theorem least_prime {m p : Nat} (hp : Least m p) :
    Erdos460.Acquisition.Prime p := by
  refine ⟨by have := hp.1; omega,?_⟩
  intro q hq
  by_cases hq1 : q=1
  · exact Or.inl hq1
  · have hq0 : q ≠ 0 := by
      intro he
      rw [he] at hq
      have hz := Nat.zero_dvd.mp hq
      have := hp.1
      omega
    have hqp := Nat.le_of_dvd (by have := hp.1; omega : 0<p) hq
    have hpq := hp.2.2 q (by omega) (Nat.dvd_trans hq hp.2.1)
    exact Or.inr (by omega)

theorem deep_implies_relaxed {n F G a : Nat} (hF : 1≤F) (hG : 1≤G)
    (h : Deep (n-a) (F*a)) : Relaxed n G a := by
  intro d hd hdiv
  have h1 := h d hd hdiv
  have h2 := Nat.mul_le_mul_right a hF
  have h3 := Nat.mul_le_mul_right d hG
  omega

theorem near_iff_least {n F G a : Nat} (ha : a<n) :
    Near n F G a ↔ ∃ p, Least (n-a) p ∧ a<G*p ∧ p≤F*a := by
  classical
  constructor
  · intro h
    by_cases hm : 1<n-a
    · obtain ⟨p,hp⟩ := least_exists hm
      refine ⟨p,hp,h.1 p hp.1 hp.2.1,?_⟩
      by_cases hle : p≤F*a
      · exact hle
      · exfalso
        apply h.2
        intro d hd hdiv
        have hpd := hp.2.2 d hd hdiv
        omega
    · exfalso
      apply h.2
      have he : n-a=1 := by omega
      rw [he]
      exact deep_unit _
  · rintro ⟨p,hp,hlo,hhi⟩
    refine ⟨?_,?_⟩
    · intro d hd hdiv
      have hpd := hp.2.2 d hd hdiv
      have hmul := Nat.mul_le_mul_left G hpd
      omega
    · intro h
      have hh := h p hp.1 hp.2.1
      omega

/-- Exact reconstruction from the least-factor row. The row index may
be much larger than (log n)^2; no selection is required. -/
theorem near_row {n F G a : Nat} (ha : a<n) (h : Near n F G a) :
    ∃ p j, Least (n-a) p ∧ Erdos460.Acquisition.Prime p ∧
      p≤F*a ∧ j<G ∧
      a=n%p+j*p ∧ n-a=p*(n/p-j) := by
  obtain ⟨p,hp,hlo,hhi⟩ := (near_iff_least ha).mp h
  have hpos : 0<p := by have := hp.1; omega
  have hm := Nat.mul_div_cancel' hp.2.1
  have hn : n=a+p*((n-a)/p) := by omega
  have hq : n/p=a/p+(n-a)/p := by
    calc
      n/p = (a+p*((n-a)/p))/p := congrArg (fun x => x/p) hn
      _ = _ := Nat.add_mul_div_left a ((n-a)/p) hpos
  have hr : n%p=a%p := by
    calc
      n%p = (a+p*((n-a)/p))%p := congrArg (fun x => x%p) hn
      _ = _ := Nat.add_mul_mod_self_left a p ((n-a)/p)
  have hrem := Nat.mod_add_div a p
  refine ⟨p,a/p,hp,least_prime hp,hhi,
    (Nat.div_lt_iff_lt_mul hpos).mpr hlo,?_,?_⟩
  · rw [hr,Nat.mul_comm (a/p) p]
    omega
  · rw [hq,Nat.add_sub_cancel_left,hm]

theorem row_injective {n p j a b : Nat}
    (ha : a=n%p+j*p) (hb : b=n%p+j*p) : a=b := by omega

/-- If a relaxed offset is not actually selected, it lies in the
unconditional all-mark annulus. If a selected offset fails the relaxed
test, it lies in the ordinary selected fringe. -/
theorem selection_disagreement {b : Bool} {n F G a : Nat}
    {S : Nat → Prop} (g : Greedy b n S) (ha : 0<a) (han : a<n)
    (hF : 1≤F) (hG : 1≤G) :
    (Relaxed n G a → ¬ S a → Near n F G a) ∧
    (S a → ¬ Relaxed n G a → Fringe n F S a) := by
  constructor
  · intro hr hs
    refine ⟨hr,?_⟩
    intro hd
    have hmul := Nat.mul_le_mul_right a hF
    exact hs (deep_forced g ha han (deep_mono hd (by omega)))
  · intro hs hr
    exact ⟨hs,fun hd => hr (deep_implies_relaxed hF hG hd)⟩

theorem allmark_weight_bounds {b : Bool} {n F G : Nat}
    {S : Nat → Prop} (g : Greedy b n S) (xs : List Nat) (w : Nat → Nat)
    (hxs : ∀ a ∈ xs, 0<a ∧ a<n) (hF : 1≤F) (hG : 1≤G) :
    bill (Relaxed n G) w xs ≤ bill S w xs + bill (Near n F G) w xs ∧
    bill S w xs ≤ bill (Relaxed n G) w xs + bill (Fringe n F S) w xs := by
  constructor
  · apply bill_bound
    intro a ha
    obtain ⟨ha0,han⟩ := hxs a ha
    have hd := (selection_disagreement g ha0 han hF hG).1
    by_cases hr : Relaxed n G a
    · by_cases hs : S a
      · simp [charge,hr,hs]
      · have hn := hd hr hs
        simp [charge,hr,hs,hn]
    · simp [charge,hr]
  · apply bill_bound
    intro a ha
    obtain ⟨ha0,han⟩ := hxs a ha
    have hd := (selection_disagreement g ha0 han hF hG).2
    by_cases hs : S a
    · by_cases hr : Relaxed n G a
      · simp [charge,hs,hr]
      · have hf := hd hs hr
        simp [charge,hs,hr,hf]
    · simp [charge,hs]

/-- For the direct rectangle sieve, both the logarithmic interval loss
and the logarithmic roughness cutoff must fit in the same error budget.
This statement is only the scalar incompatibility, not an analytic
impossibility theorem for all methods. -/
theorem rectangle_budget_impossible (u v e : Nat)
    (hsize : 2*e<u) (hshort : u≤v+e) (hsift : v≤e) : False := by
  omega

def Far (n G : Nat) (S : Nat → Prop) (a : Nat) : Prop :=
  S a ∧ ¬ Relaxed n G a

theorem far_least {n G a : Nat} (ha : a<n) (hf : ¬Relaxed n G a) :
    ∃ p, Least (n-a) p ∧ G*p≤a := by
  by_cases hm : 1<n-a
  · obtain ⟨p,hp⟩ := least_exists hm
    refine ⟨p,hp,?_⟩
    by_cases hle : G*p≤a
    · exact hle
    · exfalso
      apply hf
      intro d hd hdiv
      have hp' := hp.2.2 d hd hdiv
      have hmul := Nat.mul_le_mul_left G hp'
      omega
  · exfalso
    apply hf
    intro d hd hdiv
    have hle := Nat.le_of_dvd (by omega : 0<n-a) hdiv
    omega

theorem far_label_unique {b : Bool} {n a c p : Nat} {S : Nat → Prop}
    (g : Greedy b n S) (ha : S a) (hc : S c)
    (hpa : Least (n-a) p) (hpc : Least (n-c) p) : a=c := by
  by_cases he : a=c
  · exact he
  · exfalso
    by_cases hlt : a<c
    · have h := ((g c).mp hc).2.2.2 a ha hlt
      exact Nat.not_coprime_of_dvd_of_dvd (by have := hpa.1; omega)
        hpc.2.1 hpa.2.1 h
    · have h := ((g a).mp ha).2.2.2 c hc (by omega)
      exact Nat.not_coprime_of_dvd_of_dvd (by have := hpa.1; omega)
        hpa.2.1 hpc.2.1 h

theorem scaled_far_charge {K G a p : Nat} (hp : 0<p) (h : G*p≤a) :
    G*(K/a) ≤ K/p := by
  apply (Nat.le_div_iff_mul_le hp).mpr
  calc
    G*(K/a)*p = (K/a)*(G*p) := by
      rw [Nat.mul_comm G (K/a),Nat.mul_assoc]
    _ ≤ (K/a)*a := Nat.mul_le_mul_left _ h
    _ ≤ K := Nat.div_mul_le_self K a

/-- A concrete list of far selected offsets admits a distinct prime
list paying its entire scaled reciprocal mass. No analytic input. -/
theorem far_prime_bill {b : Bool} {n G : Nat} {S : Nat → Prop}
    (g : Greedy b n S) (xs : List Nat) (K : Nat)
    (hnd : xs.Nodup) (hxs : ∀ a ∈ xs, Far n G S a) :
    ∃ ps : List Nat, ps.Nodup ∧
      (∀ p ∈ ps, Erdos460.Acquisition.Prime p ∧ p<n) ∧
      G*(xs.map (fun a => K/a)).sum ≤ (ps.map (fun p => K/p)).sum := by
  classical
  let f : Nat → Nat := fun a =>
    if h : Far n G S a then Classical.choose (far_least ((g a).mp h.1).2.1 h.2) else 0
  have hspec : ∀ a ∈ xs, Least (n-a) (f a) ∧ G*f a≤a := by
    intro a ha
    have h := hxs a ha
    simp only [f,h,dite_eq_left]
    exact Classical.choose_spec (far_least ((g a).mp h.1).2.1 h.2)
  have hinj : ∀ a ∈ xs, ∀ c ∈ xs, f a=f c → a=c := by
    intro a ha c hc he
    have hp := (hspec a ha).1
    rw [he] at hp
    exact far_label_unique g (hxs a ha).1 (hxs c hc).1 hp (hspec c hc).1
  have hmap (ys : List Nat) (hy : ∀ a ∈ ys, a ∈ xs) (hn : ys.Nodup) :
      (ys.map f).Nodup := by
    induction ys with
    | nil => simp
    | cons a as ih =>
      rw [List.map_cons,List.nodup_cons]
      obtain ⟨ha,ht⟩ := List.nodup_cons.mp hn
      refine ⟨?_,ih (fun c hc => hy c (by simp [hc])) ht⟩
      intro hm
      obtain ⟨c,hc,he⟩ := List.mem_map.mp hm
      have heq := hinj c (hy c (by simp [hc])) a (hy a (by simp)) he
      exact ha (heq ▸ hc)
  have hsum (ys : List Nat) (hy : ∀ a ∈ ys, a ∈ xs) :
      G*(ys.map (fun a => K/a)).sum ≤
        ((ys.map f).map (fun p => K/p)).sum := by
    induction ys with
    | nil => simp
    | cons a as ih =>
      have h := hspec a (hy a (by simp))
      have hpay := scaled_far_charge (K := K) (by have := h.1.1; omega) h.2
      have ht := ih (fun c hc => hy c (by simp [hc]))
      simp only [List.map_cons,List.sum_cons,Nat.mul_add]
      omega
  refine ⟨xs.map f,hmap xs (fun _ ha => ha) hnd,?_,hsum xs (fun _ ha => ha)⟩
  intro p hp
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
  have hl := (hspec a ha).1
  have hsel := (g a).mp (hxs a ha).1
  have hle := Nat.le_of_dvd (by omega : 0<n-a) hl.2.1
  exact ⟨least_prime hl,by omega⟩

theorem allmark_far_bounds {b : Bool} {n F G : Nat}
    {S : Nat → Prop} (g : Greedy b n S) (xs : List Nat) (w : Nat → Nat)
    (hxs : ∀ a ∈ xs, 0<a ∧ a<n) (hF : 1≤F) :
    bill (Relaxed n G) w xs ≤ bill S w xs + bill (Near n F G) w xs ∧
    bill S w xs ≤ bill (Relaxed n G) w xs + bill (Far n G S) w xs := by
  constructor
  · apply bill_bound
    intro a ha
    obtain ⟨ha0,han⟩ := hxs a ha
    by_cases hr : Relaxed n G a
    · by_cases hs : S a
      · simp [charge,hr,hs]
      · have hn : Near n F G a := ⟨hr,fun hd => hs
            (deep_forced g ha0 han (deep_mono hd (by
              have := Nat.mul_le_mul_right a hF; omega)))⟩
        simp [charge,hr,hs,hn]
    · simp [charge,hr]
  · apply bill_bound
    intro a _
    by_cases hs : S a <;> by_cases hr : Relaxed n G a <;>
      simp [charge,Far,hs,hr]

noncomputable def farList (n G : Nat) (S : Nat → Prop) (xs : List Nat) : List Nat :=
  xs.filter fun a => @decide (Far n G S a) (Classical.propDecidable _)

theorem farList_mem {n G a : Nat} {S : Nat → Prop} {xs : List Nat} :
    a ∈ farList n G S xs ↔ a ∈ xs ∧ Far n G S a := by
  classical
  simp [farList]

theorem farList_bill (n G : Nat) (S : Nat → Prop) (K : Nat) (xs : List Nat) :
    bill (Far n G S) (fun a => K/a) xs =
      ((farList n G S xs).map (fun a => K/a)).sum := by
  induction xs with
  | nil => simp [farList,bill]
  | cons a as ih =>
    by_cases h : Far n G S a
    · simp [farList,bill,charge,h,ih]
    · simp [farList,bill,charge,h,ih]

/-- Complete scaled reciprocal sandwich with the actual distinct
prime budget on one side, and the all-mark annulus on the other. -/
theorem exact_annulus_sandwich {b : Bool} {n F G : Nat}
    {S : Nat → Prop} (g : Greedy b n S) (xs : List Nat) (K : Nat)
    (hnd : xs.Nodup) (hxs : ∀ a ∈ xs, 0<a ∧ a<n) (hF : 1≤F) :
    ∃ ps : List Nat, ps.Nodup ∧
      (∀ p ∈ ps, Erdos460.Acquisition.Prime p ∧ p<n) ∧
      bill (Relaxed n G) (fun a => K/a) xs ≤
        bill S (fun a => K/a) xs + bill (Near n F G) (fun a => K/a) xs ∧
      G * bill S (fun a => K/a) xs ≤
        G * bill (Relaxed n G) (fun a => K/a) xs +
          (ps.map (fun p => K/p)).sum := by
  let ys := farList n G S xs
  have hy : ys.Nodup := by
    apply List.Nodup.sublist _ hnd
    exact List.filter_sublist
  have hyfar : ∀ a ∈ ys, Far n G S a := fun a ha => (farList_mem.mp ha).2
  obtain ⟨ps,hp,hpr,hbill⟩ := far_prime_bill g ys K hy hyfar
  have h := allmark_far_bounds (G := G) g xs (fun a => K/a) hxs hF
  have hf := farList_bill n G S K xs
  change G*((farList n G S xs).map (fun a => K/a)).sum ≤ _ at hbill
  rw [← hf] at hbill
  have hm := Nat.mul_le_mul_left G h.2
  rw [Nat.mul_add] at hm
  exact ⟨ps,hp,hpr,h.1,Nat.le_trans hm (Nat.add_le_add_left hbill _)⟩

#print axioms farList_mem
#print axioms farList_bill
#print axioms exact_annulus_sandwich

#print axioms far_least
#print axioms far_label_unique
#print axioms scaled_far_charge
#print axioms far_prime_bill
#print axioms allmark_far_bounds

#print axioms least_exists
#print axioms least_prime
#print axioms near_iff_least
#print axioms near_row
#print axioms row_injective
#print axioms selection_disagreement
#print axioms allmark_weight_bounds
#print axioms rectangle_budget_impossible
end Erdos460AllMarkAnnulus
