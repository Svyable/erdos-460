/-
Copyright 2026 Sven Hardy Benson.
Released under the MIT license as described in the file LICENSE.
-/
import research.SoleOwnerMass
open Finset
namespace Erdos460.SimultaneousOwnerMass
open Erdos460.Acquisition Erdos460.MovingLate Erdos460.SoleOwnerMass
noncomputable section
open Classical

/-- Finite residue replay for the actual anchored scan. Only primes up
to the larger of the two offsets can occur in a failed coprimality test. -/
def SameResidues (n m D : ℕ) : Prop :=
  ∀ p, Nat.Prime p → p≤D → n≡m [MOD p]

lemma small_dvd_replay {n m D p a : ℕ} (hn : D<n) (hm : D<m)
    (ha : a≤D) (hp : Nat.Prime p) (hpD : p≤D) (h : SameResidues n m D) :
    p∣n-a ↔ p∣m-a := by
  have he := h p hp hpD
  rw [←Nat.modEq_iff_dvd' (by omega : a≤n), ←Nat.modEq_iff_dvd' (by omega : a≤m)]
  exact ⟨fun z=>z.trans he,fun z=>z.trans he.symm⟩

lemma coprime_replay {n m D a b : ℕ} (hn : D<n) (hm : D<m) (ha : a≤D)
    (hb : b<a) (h : SameResidues n m D) :
    Nat.Coprime (n-a) (n-b) ↔ Nat.Coprime (m-a) (m-b) := by
  constructor
  · intro hc
    apply (coprime_iff_no_common_prime (by omega : 0<m-a)).mpr
    intro p hp hpa hpb
    have hpr := (core_prime_iff p).mp hp
    have hpd := dvd_diff_of_dvd hb (by omega : a<m) hpa hpb
    have hpD := (Nat.le_of_dvd (by omega : 0<a-b) hpd).trans (by omega : a-b≤D)
    exact Nat.not_coprime_of_dvd_of_dvd hpr.one_lt
      ((small_dvd_replay hn hm ha hpr hpD h).mpr hpa)
      ((small_dvd_replay hn hm (by omega : b≤D) hpr hpD h).mpr hpb) hc
  · intro hc
    apply (coprime_iff_no_common_prime (by omega : 0<n-a)).mpr
    intro p hp hpa hpb
    have hpr := (core_prime_iff p).mp hp
    have hpd := dvd_diff_of_dvd hb (by omega : a<n) hpa hpb
    have hpD := (Nat.le_of_dvd (by omega : 0<a-b) hpd).trans (by omega : a-b≤D)
    exact Nat.not_coprime_of_dvd_of_dvd hpr.one_lt
      ((small_dvd_replay hn hm ha hpr hpD h).mp hpa)
      ((small_dvd_replay hn hm (by omega : b≤D) hpr hpD h).mp hpb) hc

theorem selected_replay {n m D : ℕ} (hn : D<n) (hm : D<m) (h : SameResidues n m D) :
    ∀ a≤D, selected n a ↔ selected m a := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro ha
    constructor
    · intro hs
      apply (selected_greedy m a).mpr
      refine ⟨by omega,?_⟩
      intro b hb hbs
      exact (coprime_replay hn hm ha hb h).mp
        ((selected_greedy n a).mp hs |>.2 b hb ((ih b hb (by omega)).mpr hbs))
    · intro hs
      apply (selected_greedy n a).mpr
      refine ⟨by omega,?_⟩
      intro b hb hbs
      exact (coprime_replay hn hm ha hb h).mpr
        ((selected_greedy m a).mp hs |>.2 b hb ((ih b hb (by omega)).mp hbs))

/-- A genuine rejected candidate, self-rough in the square-root
cutoff sense, with exactly one earlier selected blocker. -/
def SoleMark (n b a : ℕ) : Prop :=
  b<a ∧ selected n b ∧ ¬selected n a ∧
  (∀ p,Nat.Prime p→p*p≤a→¬p∣n-a) ∧
  (∀ c,c<a→selected n c→¬Nat.Coprime (n-a) (n-c)→c=b)

lemma sole_replay {n m D b a : ℕ} (hn : D<n) (hm : D<m) (ha : a≤D)
    (h : SameResidues n m D) (hs : SoleMark n b a) : SoleMark m b a := by
  rcases hs with ⟨hba,hs,hnsel,hrough,hsole⟩
  refine ⟨hba,(selected_replay hn hm h b (by omega)).mp hs,
    (mt (selected_replay hn hm h a ha).mpr hnsel),?_,?_⟩
  · intro p hp hpp hpd
    have hp' : p≤D := by
      have hh := Nat.mul_le_mul_left p hp.one_lt.le
      omega
    exact hrough p hp hpp ((small_dvd_replay hn hm ha hp hp' h).mpr hpd)
  · intro c hc hcs hnc
    exact hsole c hc ((selected_replay hn hm h c (by omega)).mpr hcs)
      (mt (coprime_replay hn hm ha hc h).mp hnc)

/-- All constrained small primes that do not already divide the
desired owner's translate are included in a multiplier. This gives a
single harmless phase at every old prime without invoking primes in
progressions. -/
def phase (n b D : ℕ) := ∏ p∈(smallPrimes D).filter (fun p=>¬p∣n-b),p

lemma phase_pos (n b D : ℕ) : 0<phase n b D := by
  unfold phase
  exact prod_pos fun p hp=>((mem_filter.mp (mem_filter.mp hp).1).2).pos

lemma phase_has {n b D p : ℕ} (hp : Nat.Prime p) (hpD : p≤D)
    (h : ¬p∣n-b) : p∣phase n b D := by
  unfold phase
  exact dvd_prod_of_mem id (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,hpD⟩,hp⟩,h⟩)

lemma phase_only {n b D p : ℕ} (hp : Nat.Prime p) (h : p∣phase n b D) :
    p≤D ∧ ¬p∣n-b := by
  unfold phase at h
  have aux : ∀ Q : Finset ℕ, p ∣ ∏ q∈Q,q → ∃ q∈Q,p∣q := by
    intro Q
    induction Q using Finset.induction_on with
    | empty => simp [hp.not_dvd_one]
    | @insert q Q hq ih =>
      rw [prod_insert hq]
      intro hd
      rcases hp.dvd_mul.mp hd with hd|hd
      · exact ⟨q,mem_insert_self _ _,hd⟩
      · obtain ⟨z,hz,hpz⟩ := ih hd
        exact ⟨z,mem_insert_of_mem hz,hpz⟩
  obtain ⟨q,hq,hpq⟩ := aux _ h
  have hq' := (mem_filter.mp (mem_filter.mp hq).1).2
  have he : p=q := (hq'.eq_one_or_self_of_dvd p hpq).resolve_left hp.ne_one
  subst q
  exact ⟨(mem_Icc.mp (mem_filter.mp (mem_filter.mp hq).1).1).2,(mem_filter.mp hq).2⟩

/-- The new prime q is the only prime up to the new mark that divides
its translate, even after an arbitrary prescribed prefix. -/
lemma extended_unique_prime {n0 n D b X q : ℕ}
    (hn0 : D<n0) (hn : X<n) (hb : b≤D) (hDX : D≤X)
    (hq : Nat.Prime q) (hDq : D<q)
    (haX : b+phase n0 b D*q≤X)
    (hr : ∀ p,Nat.Prime p→p≤X→n≡(if p≤D then n0 else b) [MOD p]) :
    q∣n-b ∧ q∣n-(b+phase n0 b D*q) ∧
    ∀ p,Nat.Prime p→p≤b+phase n0 b D*q→p∣n-(b+phase n0 b D*q)→p=q := by
  let m := phase n0 b D
  have hm := phase_pos n0 b D
  change 0<m at hm
  change b+m*q≤X at haX
  have hqX : q≤X := by
    have h := Nat.mul_le_mul_right q (show 1≤m by omega)
    simp at h
    omega
  have hqres := hr q hq hqX
  rw [ite_eq_right (by omega : ¬q≤D)] at hqres
  have hbmod : b≡n [MOD q] := hqres.symm
  have hqown := (Nat.modEq_iff_dvd' (by omega : b≤n)).mp hbmod
  have hqdiff : b+m*q≡b [MOD q] :=
    (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left q m)).add_left b
  have hqa := (Nat.modEq_iff_dvd' (by omega : b+m*q≤n)).mp (hqdiff.trans hbmod)
  refine ⟨hqown,hqa,?_⟩
  intro p hp hpa hpd
  change p≤b+m*q at hpa
  change p∣n-(b+m*q) at hpd
  have hpX : p≤X := hpa.trans haX
  have pres := hr p hp hpX
  have pn : n≡b+m*q [MOD p] :=
    ((Nat.modEq_iff_dvd' (by omega : b+m*q≤n)).mpr hpd).symm
  by_cases hpD : p≤D
  · rw [ite_eq_left hpD] at pres
    have hn0a : n0≡b+m*q [MOD p] := pres.symm.trans pn
    by_cases hd : p∣n0-b
    · have hn0b : n0≡b [MOD p] := ((Nat.modEq_iff_dvd' (by omega : b≤n0)).mpr hd).symm
      have h0 : 0≡m*q [MOD p] :=
        Nat.ModEq.add_left_cancel' b (hn0b.symm.trans hn0a)
      have hmul := Nat.modEq_zero_iff_dvd.mp h0.symm
      rcases hp.dvd_mul.mp hmul with hpm|hpq
      · exact False.elim ((phase_only hp hpm).2 hd)
      · have he := (hq.eq_one_or_self_of_dvd p hpq).resolve_left hp.ne_one
        omega
    · have hpm : p∣m := phase_has hp hpD hd
      have hmod : b+m*q≡b [MOD p] :=
        (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hpm q)).add_left b
      exact False.elim (hd ((Nat.modEq_iff_dvd' (by omega : b≤n0)).mp
        (hn0a.trans hmod).symm))
  · rw [ite_eq_right hpD] at pres
    have h0 : 0≡m*q [MOD p] := Nat.ModEq.add_left_cancel' b (pres.symm.trans pn)
    have hmul := Nat.modEq_zero_iff_dvd.mp h0.symm
    rcases hp.dvd_mul.mp hmul with hpm|hpq
    · exact False.elim (hpD (phase_only hp hpm).1)
    · exact (hq.eq_one_or_self_of_dvd p hpq).resolve_left hp.ne_one

/-- The unique small prime automatically identifies the actual
chronological owner. All intermediate hits of that prime are rejected
by b itself, so no additional parity convention is required. -/
lemma unique_prime_sole {n a b q : ℕ} (hna : a<n) (hba : b<a)
    (hq : Nat.Prime q) (hqa2 : a<q*q) (hsel : selected n b)
    (hqb : q∣n-b) (hqa : q∣n-a)
    (huniq : ∀ p,Nat.Prime p→p≤a→p∣n-a→p=q) :
    SoleMark n b a := by
  refine ⟨hba,hsel,?_,?_,?_⟩
  · intro hs
    exact Nat.not_coprime_of_dvd_of_dvd hq.one_lt hqa hqb
      (greedy_pairwise (selected_greedy n) hs hsel (by omega))
  · intro p hp hpp hpd
    have hpa : p≤a := by
      have h := Nat.mul_le_mul_left p hp.one_lt.le
      omega
    have he := huniq p hp hpa hpd
    subst p
    omega
  · intro c hc hcs hnc
    have h := mt (coprime_iff_no_common_prime (by omega : 0<n-a)).mpr hnc
    push Not at h
    obtain ⟨p,hp,hpa,hpc⟩ := h
    have hpr := (core_prime_iff p).mp hp
    have hd := dvd_diff_of_dvd hc hna hpa hpc
    have hp' := (Nat.le_of_dvd (by omega : 0<a-c) hd).trans (Nat.sub_le _ _)
    have he := huniq p hpr hp' hpa
    subst p
    exact unique_owner (selected_greedy n) hp hcs hsel hpc hqb

def OwnerMass (n b D T : ℕ) (C : ℝ) : Prop :=
  ∃ A : Finset ℕ, (∀ a∈A,T<a∧a≤D∧SoleMark n b a) ∧
    C<∑ a∈A,1/(a:ℝ)

/-- Preserve a complete actual prefix and add an arbitrarily large
self-rough sole-owner packet, with all marks past T. -/
theorem extend_owner_mass {n0 D b : ℕ} (hn0 : D<n0) (hb : b≤D)
    (hsel : selected n0 b) (C : ℝ) (T H : ℕ) :
    ∃ n>H,∃ X≥D, X*X<n ∧ SameResidues n n0 D ∧ OwnerMass n b X T C := by
  let m := phase n0 b D
  have hm : 0<m := phase_pos n0 b D
  obtain ⟨P,hP,hC⟩ := exists_prime_tail_mass (max D (max T (m+b))) (((m:ℝ)+1)*C)
  let X := b+m*P.sup id+D+1
  let r (p : ℕ) := if p≤D then n0 else b
  have hDX : D≤X := by unfold X; omega
  obtain ⟨n,hn,hr⟩ := crt_endpoint X (max H ((X+1)*(X+1))) r
  have hnX : X<n := by
    have h : X≤(X+1)*(X+1) := by nlinarith
    omega
  have hres : SameResidues n n0 D := by
    intro p hp hpD
    have h := hr p hp (hpD.trans hDX)
    simpa [r,hpD] using h
  have hbs := (selected_replay (by omega : D<n) hn0 hres b hb).mpr hsel
  let A := P.image fun q=>b+m*q
  have hXX : X*X≤(X+1)*(X+1) := Nat.mul_le_mul (by omega) (by omega)
  refine ⟨n,by omega,X,hDX,by omega, hres,A,?_,?_⟩
  · intro a ha
    obtain ⟨q,hq,rfl⟩ := mem_image.mp ha
    have hqp := hP q hq
    have hqD : D<q := by omega
    have hqM : m+b<q := by omega
    have hqT : T<q := by omega
    have hqle : q≤P.sup id := le_sup (s:=P) (f:=id) hq
    have haX : b+m*q≤X := by
      have h := Nat.mul_le_mul_left m hqle
      unfold X; omega
    have hprime := extended_unique_prime hn0 hnX hb hDX hqp.1 hqD haX hr
    have hq2 : b+m*q<q*q := by
      have hqpos := hqp.1.pos
      have hmul := Nat.mul_le_mul_right q (show m+b+1≤q by omega)
      nlinarith
    have haT : T<b+m*q := by
      have h := Nat.mul_le_mul_right q (show 1≤m by omega)
      simp at h
      omega
    exact ⟨haT,haX, unique_prime_sole (by omega) (by have := Nat.mul_pos hm hqp.1.pos; omega) hqp.1 hq2 hbs hprime.1 hprime.2.1 hprime.2.2⟩
  · unfold A
    rw [sum_image]
    · calc
        C < ((m:ℝ)+1)⁻¹*(∑ q∈P,1/(q:ℝ)) := by
          have hpos : 0<(m:ℝ)+1 := by positivity
          exact (lt_inv_mul_iff₀ hpos).mpr (by simpa [mul_comm] using hC)
        _ = ∑ q∈P,1/(((m:ℝ)+1)*(q:ℝ)) := by
          rw [mul_sum]
          apply sum_congr rfl
          intro q hq
          simp only [one_div, mul_inv_rev]
          ring
        _ ≤ ∑ q∈P,1/((b+m*q:ℕ):ℝ) := by
          apply sum_le_sum
          intro q hq
          have hq' : b≤q := by have := (hP q hq).2; omega
          have hbq : (b:ℝ)≤q := by exact_mod_cast hq'
          push_cast
          have hqpos : 0<(q:ℝ) := by exact_mod_cast (hP q hq).1.pos
          have hmpos : 0<(m:ℝ) := by exact_mod_cast hm
          exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    · intro x _ y _ he
      exact Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel he)

/-- Every prescribed finite set of positive owners from an actual
prefix can receive arbitrarily much sole-owner rejected self-rough
mass at the SAME actual endpoint. All new marks lie beyond T but below
sqrt(n); every prefix residue and every old owner is preserved. -/
theorem simultaneous_owner_mass (n0 D : ℕ) (hn0 : D<n0) (B : Finset ℕ)
    (hB : ∀ b∈B, b≤D ∧ selected n0 b) (C : ℝ) (T H : ℕ) :
    ∃ n>H,∃ X≥D,X*X<n ∧ SameResidues n n0 D ∧
      ∀ b∈B, OwnerMass n b X T C := by
  induction B using Finset.induction_on with
  | empty =>
    obtain ⟨n,hn,hr⟩ := crt_endpoint D (max H ((D+1)*(D+1))) (fun _=>n0)
    have hDD : D*D≤(D+1)*(D+1) := Nat.mul_le_mul (by omega) (by omega)
    exact ⟨n,by omega,D,le_rfl,by omega,hr,by simp⟩
  | @insert b B hb ih =>
    have hbs := hB b (mem_insert_self b B)
    have hB' : ∀ b∈B,b≤D∧selected n0 b := fun a ha=>hB a (mem_insert_of_mem ha)
    obtain ⟨m,hm,X,hXD,hXm,hres,hMass⟩ := ih hB'
    have hXn : X<m := by
      by_cases h : X=0
      · omega
      · have h' := Nat.mul_le_mul_left X (show 1≤X by omega)
        simp at h'
        omega
    have hsel := (selected_replay (by omega : D<m) hn0 hres b hbs.1).mpr hbs.2
    obtain ⟨n,hn,Y,hYX,hYn,hres',hnew⟩ :=
      extend_owner_mass hXn (hbs.1.trans hXD) hsel C T H
    have hYn' : Y<n := by
      by_cases he : Y=0
      · omega
      · have h := Nat.mul_le_mul_left Y (show 1≤Y by omega)
        simp at h
        omega
    refine ⟨n,hn,Y,hXD.trans hYX,hYn,?_,?_⟩
    · intro p hp hpD
      exact (hres' p hp (hpD.trans hXD)).trans (hres p hp hpD)
    · intro a ha
      rcases mem_insert.mp ha with rfl|ha
      · exact hnew
      · obtain ⟨A,hA,hC⟩ := hMass a ha
        refine ⟨A,?_,hC⟩
        intro t ht
        obtain ⟨hT,htX,hs⟩ := hA t ht
        exact ⟨hT,htX.trans hYX,sole_replay hXn (by omega : X<n) htX
          (fun p hp hpX=>(hres' p hp hpX).symm) hs⟩

#print axioms selected_replay
#print axioms extended_unique_prime
#print axioms extend_owner_mass
#print axioms simultaneous_owner_mass

end
end Erdos460.SimultaneousOwnerMass
