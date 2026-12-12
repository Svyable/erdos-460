import OwnerCuts

set_option warningAsError true
namespace Erdos460.HeavyGraph
open Erdos460.Acquisition Erdos460.SeedRetirement Erdos460.OwnerCuts

/-- Equal residues of ordered natural numbers imply exact divisibility
of their difference. -/
theorem residue_gap {a b m : Nat} (hab : a≤b) (h : a%m=b%m) :
    m∣b-a := by
  have ha := Nat.mod_add_div a m
  have hb := Nat.mod_add_div b m
  have he : b-a=m*(b/m)-m*(a/m) := by omega
  rw [he,←Nat.mul_sub]
  exact Nat.dvd_mul_right _ _

/-- An affine progression with a coprime stride exhausts all residues.
The proof is a finite injection/pigeonhole argument, core Lean only. -/
theorem affine_residue {m M : Nat} (hm : 0<m) (hc : Nat.Coprime m M)
    (a r : Nat) : ∃ t<m, (a+M*t)%m=r%m := by
  let f := fun t : Nat => (a+M*t)%m
  let xs := (List.range m).map f
  have hinj : ∀ i j, i<m → j<m → f i=f j → i=j := by
    intro i j hi hj he
    by_cases hij : i<j
    · have hmul := Nat.mul_le_mul_left M (Nat.le_of_lt hij)
      have hd := residue_gap (a:=a+M*i) (b:=a+M*j) (m:=m) (by omega) he
      have hEq : a+M*j-(a+M*i)=M*(j-i) := by
        rw [Nat.mul_sub]; omega
      rw [hEq] at hd
      have hh := Nat.le_of_dvd (by omega : 0<j-i) (hc.dvd_of_dvd_mul_left hd)
      omega
    · by_cases hji : j<i
      · have hmul := Nat.mul_le_mul_left M (Nat.le_of_lt hji)
        have hd := residue_gap (a:=a+M*j) (b:=a+M*i) (m:=m) (by omega) he.symm
        have hEq : a+M*i-(a+M*j)=M*(i-j) := by
          rw [Nat.mul_sub]; omega
        rw [hEq] at hd
        have hh := Nat.le_of_dvd (by omega : 0<i-j) (hc.dvd_of_dvd_mul_left hd)
        omega
      · omega
  have hnd : xs.Nodup := by
    unfold xs
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ (List.nodup_iff_pairwise_ne.mp List.nodup_range)
    intro i j hi hj hne he
    exact hne (hinj i j (List.mem_range.mp hi) (List.mem_range.mp hj) he)
  have hsub : xs ⊆ List.range m := by
    intro b hb
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hb
    exact List.mem_range.mpr (Nat.mod_lt _ hm)
  have hr : r%m ∈ xs := by
    by_cases h : r%m∈xs
    · exact h
    · have hh : (r%m::xs).Nodup := List.nodup_cons.mpr ⟨h,hnd⟩
      have hsub' : r%m::xs ⊆ List.range m := by
        intro b hb
        rcases List.mem_cons.mp hb with rfl|hb
        · exact List.mem_range.mpr (Nat.mod_lt _ hm)
        · exact hsub hb
      have hlen := hh.length_le_of_subset hsub'
      simp [xs] at hlen
      omega
  obtain ⟨t,ht,he⟩ := List.mem_map.mp hr
  exact ⟨t,List.mem_range.mp ht,he⟩

theorem prod_pos (xs : List Nat) (h : ∀ m∈xs,0<m) : 0<xs.prod := by
  induction xs with
  | nil => decide
  | cons a xs ih =>
    rw [List.prod_cons]
    exact Nat.mul_pos (h a (by simp)) (ih (fun b hb => h b (by simp [hb])))

theorem mem_dvd_prod {p : Nat} {xs : List Nat} (h : p∈xs) : p∣xs.prod := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    rw [List.prod_cons]
    rcases List.mem_cons.mp h with rfl|hh
    · exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih hh) (Nat.dvd_mul_left _ _)

theorem coprime_prod {p : Nat} (xs : List Nat)
    (h : ∀ q∈xs, Nat.Coprime p q) : Nat.Coprime p xs.prod := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.prod_cons]
    exact (h a (by simp)).mul_right (ih (fun b hb => h b (by simp [hb])))

/-- Constructive finite CRT existence with an arbitrary lower height.
Only pairwise coprimality and positive moduli are needed. -/
theorem crt_above (xs : List Nat) (hpair : xs.Pairwise Nat.Coprime)
    (hpos : ∀ m∈xs,0<m) (f : Nat → Nat) (N : Nat) :
    ∃ n, N≤n ∧ ∀ m∈xs, n%m=f m%m := by
  have base : ∃ n, ∀ m∈xs, n%m=f m%m := by
    induction xs with
    | nil => exact ⟨0,by simp⟩
    | cons m xs ih =>
      obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp hpair
      obtain ⟨a,ha⟩ := ih htail (fun b hb => hpos b (by simp [hb]))
      have hc := coprime_prod xs hhead
      obtain ⟨t,_,ht⟩ := affine_residue (hpos m (by simp)) hc a (f m)
      refine ⟨a+xs.prod*t,?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl|hb
      · exact ht
      · have hdiv := Nat.dvd_trans (mem_dvd_prod hb) (Nat.dvd_mul_right xs.prod t)
        rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd hdiv,Nat.add_zero,Nat.mod_mod]
        exact ha b hb
  obtain ⟨a,ha⟩ := base
  let n := a+xs.prod*N
  have hmul := Nat.le_mul_of_pos_left N (prod_pos xs hpos)
  refine ⟨n,by dsimp [n]; omega,?_⟩
  intro m hm
  have hdiv := Nat.dvd_trans (mem_dvd_prod hm) (Nat.dvd_mul_right xs.prod N)
  unfold n
  rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd hdiv,Nat.add_zero,Nat.mod_mod]
  exact ha m hm

/-- Offset 1 is always selected. -/
theorem selected_one {n : Nat} (hn : 1<n) : selected n 1 := by
  apply (selected_greedy n 1).mpr
  refine ⟨hn,?_⟩
  intro a ha _
  have he : a=0 := by omega
  subst a
  apply (coprime_iff_no_common_prime (by omega : 0<n-1)).mpr
  intro p hp h1 h2
  have hh := Nat.dvd_sub (show p∣n by simpa using h2) h1
  rw [show n-(n-1)=1 by omega,Nat.dvd_one] at hh
  have := hp.1
  omega

/-- Prime acquired at first positive offset from the actual history. -/
theorem owner_one {n q : Nat} (hn : 1<n) (hq : Prime q) (h : n%q=1) :
    owner n (selected n) q=1 := by
  apply (owner_spec (selected_greedy n) hq hn).mpr
  refine ⟨selected_one hn,?_⟩
  have hh := Nat.mod_add_div n q
  rw [h] at hh
  refine ⟨n/q,by omega⟩

/-- Arbitrary graph geometry, encoded by the product of adjacent labels.
The extra wheel factor preserves anchor eligibility. -/
def graphHit (W : Nat) (qs : List Nat) (E : Nat → Nat → Bool) (p : Nat) : Nat :=
  1+W*((qs.filter (fun q => E p q)).prod)

theorem graphHit_gt_one {W : Nat} {qs : List Nat} {E : Nat → Nat → Bool} {p : Nat}
    (hW : 0<W) (hq : ∀ q∈qs,Prime q) :
    1<graphHit W qs E p := by
  have hp := prod_pos (qs.filter (fun q => E p q)) (fun q h => by
    have := (hq q (List.mem_filter.mp h).1).1
    omega)
  unfold graphHit
  have hm := Nat.mul_pos hW hp
  omega

theorem graphHit_edge {W q p : Nat} {qs : List Nat} {E : Nat → Nat → Bool}
    (hq : q∈qs) (hprime : ∀ q∈qs,Prime q) (_hnd : qs.Nodup)
    (hcop : Nat.Coprime q W) :
    q∣graphHit W qs E p-1 ↔ E p q=true := by
  unfold graphHit
  rw [Nat.add_sub_cancel_left]
  constructor
  · intro hd
    by_cases he : E p q=true
    · exact he
    · have hc : Nat.Coprime q ((qs.filter (fun r => E p r)).prod) := by
        apply coprime_prod
        intro r hr
        obtain ⟨hr',her⟩ := List.mem_filter.mp hr
        have hne : q≠r := by intro h; subst r; exact he her
        exact prime_coprime_distinct (hprime q hq) (hprime r hr') hne
      have hcd := hcop.mul_right hc
      exact False.elim (Nat.not_coprime_of_dvd_of_dvd (hprime q hq).1
        (Nat.dvd_refl q) hd hcd)
  · intro he
    exact Nat.dvd_trans (mem_dvd_prod (List.mem_filter.mpr ⟨hq,he⟩)) (Nat.dvd_mul_left _ _)

/-- Pure arithmetic translation: a first-hit row has a given label iff
that label divides the offset difference from owner 1. -/
theorem cofactor_iff_gap {n p q d : Nat}
    (hp : Prime p) (hq : Prime q) (hne : q≠p)
    (hd : d<n) (hpd : n%p=d) (hqd : n%q=1) (hd1 : 1<d) :
    q∣cofactor n p 0 ↔ q∣d-1 := by
  have hmark := Nat.mod_add_div n p
  rw [hpd] at hmark
  have hEq : n-d=p*(n/p) := by omega
  have hqowner := Nat.mod_add_div n q
  rw [hqd] at hqowner
  have hqn : q∣n-1 := ⟨n/q,by omega⟩
  have hcop := prime_coprime_distinct hq hp hne
  unfold cofactor
  simp only [Nat.sub_zero]
  constructor
  · intro h
    have hmul : q∣p*(n/p) := Nat.dvd_trans h (Nat.dvd_mul_left (n/p) p)
    have hrow : q∣n-d := by rw [hEq]; exact hmul
    have hh := Nat.dvd_sub hqn hrow
    rwa [show n-1-(n-d)=d-1 by omega] at hh
  · intro h
    have hh := Nat.dvd_sub hqn h
    rw [show n-1-(d-1)=n-d by omega,hEq] at hh
    exact hcop.dvd_of_dvd_mul_left hh

#print axioms affine_residue
#print axioms crt_above
#print axioms graphHit_edge
#print axioms cofactor_iff_gap
/-- Every member of a positive list is at most its sum. -/
theorem mem_le_sum {xs : List Nat} {p : Nat} (hp : p∈xs) : p≤xs.sum := by
  induction xs with
  | nil => simp at hp
  | cons x xs ih =>
    simp only [List.sum_cons]
    rcases List.mem_cons.mp hp with rfl|hp
    · omega
    · have := ih hp
      omega

theorem coprime_graphHit {W : Nat} {qs : List Nat} {E : Nat → Nat → Bool} {p : Nat}
    (hW : 0<W) : Nat.Coprime W (graphHit W qs E p) := by
  apply (coprime_iff_no_common_prime hW).mpr
  intro q hq hqW hqd
  have hmul := Nat.dvd_trans hqW (Nat.dvd_mul_right W ((qs.filter (fun q => E p q)).prod))
  have hh := Nat.dvd_sub hqd hmul
  rw [graphHit,show 1+W*(qs.filter (fun q => E p q)).prod-W*(qs.filter (fun q => E p q)).prod=1 by omega,
    Nat.dvd_one] at hh
  have := hq.1
  omega

theorem prime_coprime_smaller {p m : Nat} (hp : Prime p) (hm : 0<m) (hmp : m<p) :
    Nat.Coprime p m := by
  apply (coprime_iff_no_common_prime (by have := hp.1; omega : 0<p)).mpr
  intro q hq hqp hqm
  rcases hp.2 q hqp with h1|he
  · have := hq.1
    omega
  · subst q
    have := Nat.le_of_dvd hm hqm
    omega

theorem prime_not_self_coprime {p : Nat} (hp : Prime p) : ¬Nat.Coprime p p :=
  Nat.not_coprime_of_dvd_of_dvd hp.1 (Nat.dvd_refl _) (Nat.dvd_refl _)

/-- The extra common modulus enforces n=1 modulo every hit as well
as every blocker. It preserves anchor eligibility at each target. -/
def graphModulus (W : Nat) (qs ps : List Nat) (E : Nat → Nat → Bool) : Nat :=
  qs.prod*(ps.map (graphHit W qs E)).prod

theorem graphModulus_pos {W : Nat} {qs ps : List Nat} {E : Nat → Nat → Bool}
    (hW : 0<W) (hq : ∀ q∈qs,Prime q) : 0<graphModulus W qs ps E := by
  unfold graphModulus
  apply Nat.mul_pos
  · exact prod_pos qs (fun q h => by have := (hq q h).1; omega)
  · apply prod_pos
    intro d hd
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hd
    have := graphHit_gt_one (E:=E) (p:=p) hW hq
    omega

theorem graphModulus_gt_one {W : Nat} {qs ps : List Nat} {E : Nat → Nat → Bool}
    (hW : 0<W) (hq : ∀ q∈qs,Prime q) (hqs : qs≠[]) :
    1<graphModulus W qs ps E := by
  cases he : qs with
  | nil => exact False.elim (hqs he)
  | cons q rs =>
    have hq' := (hq q (by simp [he])).1
    have hqdiv : q∣graphModulus W qs ps E := by
      unfold graphModulus
      exact Nat.dvd_trans (mem_dvd_prod (by simp [he] : q∈qs)) (Nat.dvd_mul_right _ _)
    have hh := Nat.le_of_dvd (graphModulus_pos (E:=E) (ps:=ps) hW hq) hqdiv
    rw [he] at hh
    omega

theorem wheel_coprime_graphModulus {W : Nat} {qs ps : List Nat} {E : Nat → Nat → Bool}
    (hW : 0<W) (hc : ∀ q∈qs,Nat.Coprime W q) :
    Nat.Coprime W (graphModulus W qs ps E) := by
  unfold graphModulus
  apply (coprime_prod qs hc).mul_right
  apply coprime_prod
  intro d hd
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hd
  exact coprime_graphHit hW

theorem target_coprime_graphModulus {W p : Nat} {qs ps : List Nat} {E : Nat → Nat → Bool}
    (hW : 0<W) (hq : ∀ q∈qs,Prime q) (hp : Prime p)
    (hpq : ∀ q∈qs,q<p) (hpd : ∀ r∈ps,graphHit W qs E r<p) :
    Nat.Coprime p (graphModulus W qs ps E) := by
  unfold graphModulus
  apply (coprime_prod qs (fun q h => prime_coprime_smaller hp
    (by have := (hq q h).1; omega) (hpq q h))).mul_right
  apply coprime_prod
  intro d hd
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hd
  exact prime_coprime_smaller hp (by have := graphHit_gt_one (E:=E) (p:=r) hW hq; omega) (hpd r hr)

theorem coprime_ne {a b : Nat} (ha : 1<a) (h : Nat.Coprime a b) : a≠b := by
  intro he
  subst b
  exact Nat.not_coprime_of_dvd_of_dvd ha (Nat.dvd_refl _) (Nat.dvd_refl _) h

/-- Finite graph realization as a single arithmetic progression of
endpoints; the residue constraints include the actual physical hits. -/
theorem graph_residues_above (W : Nat) (qs ps : List Nat) (E : Nat → Nat → Bool)
    (hW : 1<W) (hqs : qs≠[]) (hq : ∀ q∈qs,Prime q)
    (hc : ∀ q∈qs,Nat.Coprime W q)
    (hp : ∀ p∈ps,Prime p ∧ W<p ∧ (∀ q∈qs,q<p) ∧
      (∀ r∈ps,graphHit W qs E r<p))
    (hpair : ps.Pairwise Nat.Coprime) (N : Nat) :
    ∃ n, N≤n ∧ W∣n ∧ (∀ q∈qs,n%q=1) ∧
      (∀ p∈ps,n%p=graphHit W qs E p ∧ n%(graphHit W qs E p)=1) := by
  let B := graphModulus W qs ps E
  have hB : 1<B := graphModulus_gt_one (by omega) hq hqs
  have hwB : Nat.Coprime W B := wheel_coprime_graphModulus (by omega) hc
  have hpB : ∀ p∈ps,Nat.Coprime p B := fun p hm =>
    target_coprime_graphModulus (by omega) hq (hp p hm).1 (hp p hm).2.2.1 (hp p hm).2.2.2
  have hwp : ∀ p∈ps,Nat.Coprime W p := fun p hm =>
    (prime_coprime_smaller (hp p hm).1 (by omega) (hp p hm).2.1).symm
  have hpair' : (W::B::ps).Pairwise Nat.Coprime := by
    apply List.pairwise_cons.mpr
    refine ⟨?_,List.pairwise_cons.mpr ⟨fun p hm => (hpB p hm).symm,hpair⟩⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact hwB
    · exact hwp a ha
  have hpos : ∀ a∈W::B::ps,0<a := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · omega
    · rcases List.mem_cons.mp ha with rfl|ha
      · omega
      · have := (hp a ha).1.1
        omega
  let f := fun a : Nat => if a=W then 0 else if a=B then 1 else graphHit W qs E a
  obtain ⟨n,hn,hnres⟩ := crt_above (W::B::ps) hpair' hpos f N
  have hnW : W∣n := by
    apply Nat.dvd_of_mod_eq_zero
    have hh := hnres W (by simp)
    simpa [f] using hh
  have hnB : n%B=1 := by
    have hh := hnres B (by simp)
    have hne := (coprime_ne hW hwB).symm
    simpa [f,hne,Nat.mod_eq_of_lt hB] using hh
  refine ⟨n,hn,hnW,?_,?_⟩
  · intro q hq'
    have hdiv : q∣B := by unfold B graphModulus; exact Nat.dvd_trans (mem_dvd_prod hq') (Nat.dvd_mul_right _ _)
    have hmod := Nat.mod_mod_of_dvd n hdiv
    rw [hnB,Nat.mod_eq_of_lt (hq q hq').1] at hmod
    exact hmod.symm
  · intro p hp'
    have hneW : p≠W := by have := (hp p hp').2.1; omega
    have hneB := coprime_ne (hp p hp').1.1 (hpB p hp')
    have hh := hnres p (by simp [hp'])
    have hlt := (hp p hp').2.2.2 p hp'
    have hdiv : graphHit W qs E p∣B := by
      unfold B graphModulus
      exact Nat.dvd_trans (mem_dvd_prod (List.mem_map.mpr ⟨p,hp',rfl⟩)) (Nat.dvd_mul_left _ _)
    have hmod := Nat.mod_mod_of_dvd n hdiv
    rw [hnB,Nat.mod_eq_of_lt (graphHit_gt_one (E:=E) (p:=p) (by omega) hq)] at hmod
    exact ⟨by simpa [f,hneW,hneB,Nat.mod_eq_of_lt hlt] using hh,hmod.symm⟩

theorem prefix_killed {W n D d : Nat} (hW : W∣n)
    (hwheel : ∀ p,Prime p → p≤D → p∣W) (hn : D<n)
    (hd : 0<d) (hD : d≤D) : selected n d ↔ d=1 := by
  constructor
  · intro hs
    by_cases he : d=1
    · exact he
    · obtain ⟨p,hp,hpd⟩ := prime_factor (by omega : 1<d)
      have hpD := Nat.le_trans (Nat.le_of_dvd hd hpd) hD
      have hpn := Nat.dvd_trans (hwheel p hp hpD) hW
      have hmark := Nat.dvd_sub hpn hpd
      have hzero := greedy_zero (selected_greedy n) (by omega)
      have hc := ((selected_greedy n d).mp hs).2 0 hd hzero
      exact False.elim (Nat.not_coprime_of_dvd_of_dvd hp.1 hmark hpn (by simpa using hc))
  · intro he
    subst d
    exact selected_one (by omega)

/-- If the actual first hit of p is rejected, it has no earlier owner. -/
theorem rejected_first_hit_late {n p d : Nat} (hp : Prime p)
    (hd : d<n) (hpd : n%p=d) (hno : ¬selected n d) :
    d<owner n (selected n) p := by
  by_cases h : d<owner n (selected n) p
  · exact h
  · have ha : owner n (selected n) p<n := by omega
    have ha' := (owner_spec (selected_greedy n) hp ha).mp rfl
    have hlt : owner n (selected n) p≤d := by omega
    have hmod : n%p=(owner n (selected n) p)%p := by
      calc
        n%p = (owner n (selected n) p+(n-owner n (selected n) p))%p := congrArg (fun x : Nat => x%p) (by omega)
        _ = (owner n (selected n) p)%p := by rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd ha'.2,Nat.add_zero,Nat.mod_mod]
    have hdp : d<p := by
      rw [←hpd]
      exact Nat.mod_lt _ (by have := hp.1; omega)
    rw [hpd,Nat.mod_eq_of_lt (by omega)] at hmod
    exact False.elim (hno (hmod ▸ ha'.1))

theorem anchor_eligible_of_residue_one {n d : Nat} (hd : d<n) (hres : n%d=1) :
    Nat.Coprime (n-d) n := by
  apply (coprime_iff_no_common_prime (by omega : 0<n-d)).mpr
  intro q hq hmark hqn
  have hqd := Nat.dvd_sub hqn hmark
  rw [show n-(n-d)=d by omega] at hqd
  have hmod := Nat.mod_mod_of_dvd n hqd
  rw [hres,Nat.mod_eq_zero_of_dvd hqn,Nat.mod_eq_of_lt hq.1] at hmod
  omega

/-- Including every prime through D in the wheel makes every supplied
first-hit cofactor D-rough, not merely coprime to the anchor. -/
theorem first_hit_cofactor_rough {n p d W D : Nat}
    (hnW : W∣n) (hwheel : ∀ r,Prime r → r≤D → r∣W)
    (hpd : n%p=d) (hslot : 0<n/p) (hcop : Nat.Coprime (n-d) n) :
    ∀ r,Prime r → r∣cofactor n p 0 → D<r := by
  intro r hr hrc
  by_cases h : D<r
  · exact h
  · have hrn := Nat.dvd_trans (hwheel r hr (by omega)) hnW
    have he : hit n p 0=d := by simp [hit,hpd]
    have hrow : r∣n-d := by
      rw [←he,hit_factor hslot]
      exact Nat.dvd_trans hrc (Nat.dvd_mul_left _ _)
    exact False.elim (Nat.not_coprime_of_dvd_of_dvd hr.1 hrow hrn hcop)

/-- THE CRT falsifier: every supplied finite graph can be realized
on actual first-hit rows, in the strict square-root middle, with all
specified blockers owned at 1 and a unit-cost prefix through D.
The exact equivalence refers to the specified label list, not every
possible prime divisor of the marks. -/
theorem realize_heavy_graph (W D Z R N : Nat) (qs ps : List Nat)
    (E : Nat → Nat → Bool)
    (hW : 1<W) (hD : 1≤D) (hwheel : ∀ p,Prime p → p≤D → p∣W)
    (hqs : qs≠[]) (hq : ∀ q∈qs,Prime q ∧ Z<q)
    (hc : ∀ q∈qs,Nat.Coprime W q) (hqnd : qs.Nodup)
    (hp : ∀ p∈ps,Prime p ∧ W<p ∧ (∀ q∈qs,q<p ∧ R*q<p) ∧
      (∀ r∈ps,graphHit W qs E r<p))
    (hpair : ps.Pairwise Nat.Coprime) :
    ∃ n, N≤n ∧ W∣n ∧ D<n ∧ (∀ d, 0<d → d≤D → (selected n d ↔ d=1)) ∧
      (∀ q∈qs,owner n (selected n) q=1) ∧
      (∀ p∈ps, let d := graphHit W qs E p
        d*d<n ∧ 1<d ∧ d<p ∧ hit n p 0=d ∧ 0<n/p ∧ Nat.Coprime (n-d) n ∧
        (∀ r,Prime r → r∣cofactor n p 0 → D<r) ∧
        (∀ q∈qs, Legal n Z R (owner n (selected n)) (p,0) q ↔ E p q=true) ∧
        ((∃ q∈qs,E p q=true) → ¬selected n d ∧ d<owner n (selected n) p)) := by
  let H := N+D+2+ps.sum+(ps.map (fun p => (graphHit W qs E p)*(graphHit W qs E p))).sum
  have hqp : ∀ q∈qs,Prime q := fun q h => (hq q h).1
  obtain ⟨n,hn,hnW,hnq,hnp⟩ := graph_residues_above W qs ps E hW hqs hqp hc
    (fun p hm => ⟨(hp p hm).1,(hp p hm).2.1,fun q hq' => ((hp p hm).2.2.1 q hq').1,(hp p hm).2.2.2⟩)
    hpair H
  have hD' : D<n := by dsimp [H] at hn; omega
  have h1n : 1<n := by omega
  have hown : ∀ q∈qs,owner n (selected n) q=1 := fun q hm => owner_one h1n (hqp q hm) (hnq q hm)
  refine ⟨n,by dsimp [H] at hn; omega,hnW,hD',fun d hd hD'' => prefix_killed hnW hwheel hD' hd hD'',
    hown,?_⟩
  intro p hp'
  dsimp only
  let d := graphHit W qs E p
  have hd1 : 1<d := graphHit_gt_one (by omega) hqp
  have hdp : d<p := (hp p hp').2.2.2 p hp'
  have hsq : d*d<n := by
    have hh := mem_le_sum (List.mem_map.mpr ⟨p,hp',rfl⟩ :
      d*d∈ps.map (fun p => (graphHit W qs E p)*(graphHit W qs E p)))
    dsimp [H] at hn
    omega
  have hpn : p<n := by
    have hh := mem_le_sum hp'
    dsimp [H] at hn
    omega
  have hdn : d<n := by omega
  have hres : n%p=d := (hnp p hp').1
  have hhit : hit n p 0=d := by simp [hit,hres]
  have hslot : 0<n/p := Nat.div_pos_iff.mpr ⟨by have := (hp p hp').1.1; omega,by omega⟩
  have hlegal : ∀ q∈qs, Legal n Z R (owner n (selected n)) (p,0) q ↔ E p q=true := by
    intro q hq'
    have hqprime := hqp q hq'
    have hneq : q≠p := by have := ((hp p hp').2.2.1 q hq').1; omega
    have hgap := cofactor_iff_gap (hp p hp').1 hqprime hneq hdn hres (hnq q hq') hd1
    have hE := graphHit_edge (E:=E) (p:=p) hq' hqp hqnd ((hc q hq').symm)
    constructor
    · intro hl
      exact hE.mp (hgap.mp hl.2.2.1)
    · intro he
      refine ⟨hqprime,hneq,hgap.mpr (hE.mpr he),(hq q hq').2,?_ ,?_,((hp p hp').2.2.1 q hq').2⟩
      · rw [hown q hq']
        decide
      · change owner n (selected n) q<hit n p 0
        rw [hown q hq',hhit]
        exact hd1
  have hac := anchor_eligible_of_residue_one hdn (hnp p hp').2
  refine ⟨hsq,hd1,hdp,hhit,hslot,hac,first_hit_cofactor_rough hnW hwheel hres hslot hac,hlegal,?_⟩
  rintro ⟨q,hq',he⟩
  have hl := (hlegal q hq').mpr he
  have hno : ¬selected n d := by
    intro hs
    have hqrow : q∣n-d := by
      rw [←hhit,hit_factor hslot]
      exact Nat.dvd_trans hl.2.2.1 (Nat.dvd_mul_left _ _)
    have hqowner := (owner_spec (selected_greedy n) (hqp q hq') h1n).mp (hown q hq')
    exact Nat.not_coprime_of_dvd_of_dvd (hqp q hq').1 hqrow hqowner.2
      ((selected_greedy n d).mp hs |>.2 1 hd1 hqowner.1)
  exact ⟨hno,rejected_first_hit_late (hp p hp').1 hdn hres hno⟩

#print axioms graph_residues_above
#print axioms prefix_killed
#print axioms rejected_first_hit_late
#print axioms anchor_eligible_of_residue_one
#print axioms realize_heavy_graph

/-- Exact CRT height budget. Reducing the seed to a least residue and
lifting once past N costs less than two complete periods. -/
theorem crt_height (xs : List Nat) (hpair : xs.Pairwise Nat.Coprime)
    (hpos : ∀ m∈xs,0<m) (f : Nat → Nat) (N : Nat) :
    ∃ n, N≤n ∧ n<N+2*xs.prod ∧ ∀ m∈xs, n%m=f m%m := by
  obtain ⟨a,_,ha⟩ := crt_above xs hpair hpos f 0
  let M := xs.prod
  have hM : 0<M := prod_pos xs hpos
  let n := a%M+M*(N/M+1)
  have hrem := Nat.mod_lt a hM
  have hremN := Nat.mod_lt N hM
  have hdiv := Nat.mod_add_div N M
  have hnlo : N≤n := by
    unfold n
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have hnhi : n<N+2*M := by
    unfold n
    rw [Nat.mul_add,Nat.mul_one]
    omega
  refine ⟨n,hnlo,hnhi,?_⟩
  intro m hm
  have hd : m∣M := mem_dvd_prod hm
  have hmul := Nat.dvd_trans hd (Nat.dvd_mul_right M (N/M+1))
  unfold n
  rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd hmul,Nat.add_zero,Nat.mod_mod_of_dvd a hd,Nat.mod_mod]
  exact ha m hm

theorem range_filter_one (t : Nat) :
    (List.range (t+2)).filter (fun d => decide (d=1))=[1] := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [show t+1+2=(t+2)+1 by omega,List.range_succ,List.filter_append,ih]
    have ht : t+2≠1 := by omega
    simp [ht]

/-- The prefix invariant is an exact reciprocal statement, not
merely a selection count. -/
theorem prefix_cost_one {W n D : Nat} (hW : W∣n)
    (hwheel : ∀ p,Prime p → p≤D → p∣W) (hn : D<n) (hD : 1≤D) :
    harmonic ((greedySupport n (selected n)).filter
      (fun d => decide (d≤D)))=1 := by
  classical
  unfold greedySupport
  rw [List.filter_filter]
  have he : (List.range n).filter
      (fun d => decide (d≤D) && decide (0<d ∧ selected n d)) =
      (List.range n).filter (fun d => decide (d=1)) := by
    apply List.filter_congr
    intro d hd
    by_cases h1 : d=1
    · subst d
      simp [hD,selected_one (by omega : 1<n)]
    · by_cases h0 : d=0
      · subst d
        simp
      · by_cases hcut : d≤D
        · have hno : ¬selected n d := fun hs => h1 ((prefix_killed hW hwheel hn (by omega : 0<d) hcut).mp hs)
          simp [hcut,h1,hno]
        · simp [hcut,h1]
  rw [he,show n=(n-2)+2 by omega,range_filter_one]
  change ((1 : Rat) / Rat.ofInt 1)+0=1
  rw [Rat.add_zero]
  change ((1:Int):Rat)/((1:Int):Rat)=1

  rw [←Rat.divInt_eq_div]
  exact Rat.divInt_self' (by decide : (1:Int)≠0)

#print axioms crt_height
#print axioms prefix_cost_one

#print axioms first_hit_cofactor_rough

end Erdos460.HeavyGraph
