/-
Copyright 2026 Sven Hardy Benson.
Released under the MIT license as described in the file LICENSE.
-/
import research.WheelDensity
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Combinatorics.Pigeonhole
open Finset
namespace Erdos460.SoleOwnerMass
open Erdos460.Acquisition Erdos460.MovingLate
noncomputable section
open Classical

def smallPrimes (b : ℕ) := (Icc 2 b).filter Nat.Prime
def W (b : ℕ) := wheel (smallPrimes b)

lemma W_pos (b : ℕ) : 0<W b :=
  wheel_pos _ (fun _ hp=>(mem_filter.mp hp).2)

lemma prime_dvd_W {p b : ℕ} (hp : Nat.Prime p) (hpb : p≤b) :
    p∣W b := dvd_prod_of_mem id (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,hpb⟩,hp⟩)

def correction (c p : ℕ) := if (2*c)%p=1 then 2 else 1

lemma correction_bounds {c p : ℕ} (hp : Nat.Prime p) :
    0<correction c p ∧ correction c p<p ∧ correction c p%p≠(2*c)%p := by
  unfold correction
  split_ifs with h
  · have hp3 : 2<p := by
      by_contra! hh
      have he : p=2 := by have := hp.two_le; omega
      subst p
      simp at h
    rw [Nat.mod_eq_of_lt hp3,h]
    omega
  · have hp1 := hp.one_lt
    rw [Nat.mod_eq_of_lt hp1]
    exact ⟨by decide,hp1,Ne.symm h⟩

lemma correction_two (c : ℕ) : correction c 2=1 := by
  simp [correction]

lemma core_prime_iff (p : ℕ) : Acquisition.Prime p ↔ Nat.Prime p := by
  rw [Nat.prime_def,Acquisition.Prime]
  constructor
  · intro h; exact ⟨by omega,h.2⟩
  · intro h; exact ⟨by omega,h.2⟩

lemma dvd_diff_of_dvd {n a c p : ℕ} (hc : c<a) (ha : a<n)
    (hpa : p∣n-a) (hpc : p∣n-c) : p∣a-c := by
  have h := Nat.dvd_sub hpc hpa
  rwa [show n-c-(n-a)=a-c by omega] at h

/-- Prescribe residues at each small prime; select an endpoint past
any specified height without changing those residue data. -/
lemma crt_endpoint (X H : ℕ) (r : ℕ→ℕ) :
    ∃ n>H,∀ p, Nat.Prime p→p≤X→n≡r p [MOD p] := by
  let Q := smallPrimes X
  have hQ : ∀ q∈Q,Nat.Prime q := fun _ hq=>(mem_filter.mp hq).2
  have hpair : (↑Q : Set ℕ).Pairwise (Function.onFun Nat.Coprime id) := by
    intro p hp q hq hne
    apply (hQ p hp).coprime_iff_not_dvd.mpr
    intro hd
    exact hne (((hQ q hq).eq_one_or_self_of_dvd p hd).resolve_left (hQ p hp).ne_one)
  let z := Nat.chineseRemainderOfFinset r id Q (fun q hq=>(hQ q hq).ne_zero) hpair
  let M := ∏ q∈Q,q
  have hM : 0<M := prod_pos fun q hq=>(hQ q hq).pos
  let n := z.val+(H+1)*M
  have hn : H<n := by dsimp [n]; nlinarith
  refine ⟨n,hn,?_⟩
  intro p hp hpX
  have hpQ : p∈Q := mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,hpX⟩,hp⟩
  have hd : p∣M := dvd_prod_of_mem id hpQ
  have hd' : p∣(H+1)*M := dvd_mul_of_dvd_right hd _
  have hh := (z.property p hpQ).add (Nat.modEq_zero_iff_dvd.mpr hd')
  simpa [n,id] using hh

def residue (b c p : ℕ) := b + if p≤b then correction c p else 0

lemma selected_owner {n b c X : ℕ} (hb : b≤X) (hn : X<n)
    (hr : ∀ p,Nat.Prime p→p≤X→n≡residue b c p [MOD p]) :
    selected n b := by
  apply (selected_greedy n b).mpr
  refine ⟨by omega,?_⟩
  intro a ha _
  apply (coprime_iff_no_common_prime (by omega : 0<n-b)).mpr
  intro p hp hpb hpa
  have hpr := (core_prime_iff p).mp hp
  have hpd := dvd_diff_of_dvd ha (by omega : b<n) hpb hpa
  have hp' : p≤b := (Nat.le_of_dvd (by omega : 0<b-a) hpd).trans (Nat.sub_le _ _)
  have hnbr : n≡b [MOD p] := ((Nat.modEq_iff_dvd' (by omega : b≤n)).mpr hpb).symm
  have hres := hr p hpr (hp'.trans hb)
  have hh : residue b c p≡b [MOD p] := hres.symm.trans hnbr
  unfold residue at hh
  rw [ite_eq_left hp'] at hh
  have hc : correction c p≡0 [MOD p] := Nat.ModEq.add_left_cancel' b (by simpa using hh)
  have hbounds := correction_bounds (c:=c) hpr
  exact (by
    change correction c p%p=0%p at hc
    rw [Nat.mod_eq_of_lt hbounds.2.1,Nat.zero_mod] at hc
    omega)

/-- The only prime up to the mark a=b+2q dividing its translate
is its designated prime q. -/
lemma unique_small_prime {n b c X q : ℕ} (hb : 2≤b) (hq : Nat.Prime q)
    (hbq : b<q) (haX : b+2*q≤X) (hn : X<n)
    (hclass : q≡c [MOD W b])
    (hr : ∀ p,Nat.Prime p→p≤X→n≡residue b c p [MOD p]) :
    q∣n-(b+2*q) ∧ ∀ p,Nat.Prime p→p≤b+2*q→p∣n-(b+2*q)→p=q := by
  have hqX : q≤X := by omega
  have hqres := hr q hq hqX
  unfold residue at hqres
  rw [ite_eq_right (by omega : ¬q≤b),add_zero] at hqres
  have hqdiff : b+2*q≡b [MOD q] := by
    have h : 2*q≡0 [MOD q] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
    exact h.add_left b
  have hqa : b+2*q≡n [MOD q] := hqdiff.trans hqres.symm
  refine ⟨(Nat.modEq_iff_dvd' (by omega : b+2*q≤n)).mp hqa,?_⟩
  intro p hp hpa hpd
  have hpX : p≤X := hpa.trans haX
  have hpres := hr p hp hpX
  have hnpa : n≡b+2*q [MOD p] := ((Nat.modEq_iff_dvd' (by omega : b+2*q≤n)).mpr hpd).symm
  have hh := hpres.symm.trans hnpa
  unfold residue at hh
  by_cases hpb : p≤b
  · rw [ite_eq_left hpb] at hh
    have h1 := Nat.ModEq.add_left_cancel' b hh
    have h2 : 2*q≡2*c [MOD p] := (hclass.of_dvd (prime_dvd_W hp hpb)).mul_left 2
    exact False.elim ((correction_bounds (c:=c) hp).2.2 (h1.trans h2))
  · rw [ite_eq_right hpb] at hh
    have h0 : 0≡2*q [MOD p] := Nat.ModEq.add_left_cancel' b hh
    have hd : p∣2*q := Nat.modEq_zero_iff_dvd.mp h0.symm
    rcases hp.dvd_mul.mp hd with h2|hq'
    · have hh := Nat.le_of_dvd (by decide : 0<2) h2
      omega
    · exact (hq.eq_one_or_self_of_dvd p hq').resolve_left hp.ne_one

/-- A translate at b+q is even, so it is rejected by the anchored
parity owner; this is why the surviving marks use b+2q. -/
lemma intermediate_rejected {n b c X q : ℕ} (hb : 2≤b) (hq : Nat.Prime q)
    (hbq : b<q) (haX : b+2*q≤X) (hn : X<n)
    (hr : ∀ p,Nat.Prime p→p≤X→n≡residue b c p [MOD p]) :
    ¬selected n (b+q) := by
  have h2 := hr 2 Nat.prime_two (by omega)
  unfold residue at h2
  rw [ite_eq_left hb,correction_two] at h2
  have hqmod : q≡1 [MOD 2] := by
    change q%2=1%2
    simpa using hq.eq_two_or_odd.resolve_left (by omega)
  have hnq : b+q≡n [MOD 2] := (hqmod.add_left b).trans h2.symm
  have hdiv : 2∣n-(b+q) := (Nat.modEq_iff_dvd' (by omega : b+q≤n)).mp hnq
  let j := n%2
  have hj : j<2 := Nat.mod_lt _ (by decide)
  have hjd : 2∣n-j := by
    have he := Nat.mod_add_div n 2
    change 2∣n-n%2
    rw [show n-n%2=2*(n/2) by omega]
    exact dvd_mul_right _ _
  have hs : selected n j := by
    have hj' : j=0∨j=1 := by omega
    rcases hj' with he|he
    · rw [he]
      exact greedy_zero (selected_greedy n) (by omega)
    · rw [he]
      exact selected_one (by omega)
  intro h
  exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) hdiv hjd
    (greedy_pairwise (selected_greedy n) h hs (by omega))

/-- Actual sole-owner obstruction: every candidate has no prime factor
at most its square root, yet is rejected by exactly the prescribed
positive owner b, through its individual distinct prime q. -/
theorem sole_owner_mark {n b c X q : ℕ} (hb : 2≤b) (hq : Nat.Prime q)
    (hbq : b<q) (haX : b+2*q≤X) (hn : X<n)
    (hclass : q≡c [MOD W b])
    (hr : ∀ p,Nat.Prime p→p≤X→n≡residue b c p [MOD p]) :
    selected n b ∧ q∣n-b ∧ q∣n-(b+2*q) ∧ ¬selected n (b+2*q) ∧
      (∀ p,Nat.Prime p→p*p≤b+2*q→¬p∣n-(b+2*q)) ∧
      (∀ a, a<b+2*q→selected n a→¬Nat.Coprime (n-(b+2*q)) (n-a)→a=b) := by
  have hs := selected_owner (by omega : b≤X) hn hr
  have hprime := unique_small_prime hb hq hbq haX hn hclass hr
  have hqres := hr q hq (by omega)
  unfold residue at hqres
  rw [ite_eq_right (by omega : ¬q≤b),add_zero] at hqres
  have hqowner : q∣n-b := (Nat.modEq_iff_dvd' (by omega : b≤n)).mp hqres.symm
  refine ⟨hs,hqowner,hprime.1,?_,?_,?_⟩
  · intro h
    exact Nat.not_coprime_of_dvd_of_dvd hq.one_lt hprime.1 hqowner
      (greedy_pairwise (selected_greedy n) h hs (by have := hq.pos; omega))
  · intro p hp hpp hpd
    have hpa : p≤b+2*q := by
      have hh := Nat.mul_le_mul_left p hp.one_lt.le
      omega
    have he := hprime.2 p hp hpa hpd
    subst p
    have hq3 : 3≤q := by omega
    have hm := Nat.mul_le_mul_right q hq3
    omega
  · intro a ha hsa hnc
    have hc := mt (coprime_iff_no_common_prime (by omega : 0<n-(b+2*q))).mpr hnc
    push Not at hc
    obtain ⟨p,hp,hpd,hpa⟩ := hc
    have hpr := (core_prime_iff p).mp hp
    have hd := dvd_diff_of_dvd ha (by omega : b+2*q<n) hpd hpa
    have hpbound : p≤b+2*q := (Nat.le_of_dvd (by omega : 0<b+2*q-a) hd).trans (Nat.sub_le _ _)
    have he := hprime.2 p hpr hpbound hpd
    subst p
    obtain ⟨k,hk⟩ := hd
    have hk1 : 1≤k := by
      by_contra! h
      have he : k=0 := by omega
      subst k
      simp at hk
      omega
    have hk2 : k≤2 := by
      by_contra! h
      have he := Nat.mul_le_mul_left q h
      omega
    have hcases : a=b ∨ a=b+q := by
      have hk' : k=1∨k=2 := by omega
      rcases hk' with h|h <;> subst k <;> simp only [mul_one,mul_two] at hk <;> omega
    rcases hcases with he|he
    · exact he
    · exact False.elim ((intermediate_rejected hb hq hbq haX hn hr) (he ▸ hsa))

lemma exists_prime_mass (K : ℝ) :
    ∃ P : Finset ℕ,(∀ p∈P,Nat.Prime p) ∧ K<∑ p∈P,1/(p:ℝ) := by
  by_contra! h
  apply not_summable_one_div_on_primes
  apply summable_of_sum_le (fun p=>Set.indicator_nonneg (fun _ _=>by positivity) p)
  intro P
  specialize h (P.filter Nat.Prime) (fun p hp=>(mem_filter.mp hp).2)
  rw [sum_filter] at h
  simpa [Set.indicator] using h

lemma exists_prime_tail_mass (D : ℕ) (K : ℝ) :
    ∃ P : Finset ℕ,(∀ p∈P,Nat.Prime p∧D<p) ∧ K<∑ p∈P,1/(p:ℝ) := by
  obtain ⟨Q,hQ,hK⟩ := exists_prime_mass (K+D+1)
  let A := Q.filter fun p=>D<p
  let B := Q.filter fun p=>¬D<p
  have hBsub : B⊆range (D+1) := by
    intro p hp
    exact mem_range.mpr (by have := (mem_filter.mp hp).2; omega)
  have hBcard : B.card≤D+1 := (card_le_card hBsub).trans_eq (card_range _)
  have hBpos : ∀ p∈B,0<p := fun p hp=>(hQ p (mem_filter.mp hp).1).pos
  have hB : (∑ p∈B,1/(p:ℝ))≤D+1 :=
    (recipMass_le_card hBpos).trans (by exact_mod_cast hBcard)
  have he := sum_filter_add_sum_filter_not Q (fun p=>D<p) (fun p : ℕ=>1/(p:ℝ))
  change (∑ p∈A,1/(p:ℝ))+(∑ p∈B,1/(p:ℝ))=∑ p∈Q,1/(p:ℝ) at he
  exact ⟨A,fun p hp=>⟨hQ p (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩,by linarith⟩

/-- Finite weighted pigeonhole. No Dirichlet prime theorem is needed:
select whichever residue class contains enough of a finite divergent
prime packet, and choose the CRT corrections to match that class. -/
lemma exists_common_residue_mass (b D : ℕ) (K : ℝ) :
    ∃ c : ℕ,∃ P : Finset ℕ,
      (∀ p∈P,Nat.Prime p∧D<p∧p≡c [MOD W b]) ∧ K<∑ p∈P,1/(p:ℝ) := by
  obtain ⟨Q,hQ,hK⟩ := exists_prime_tail_mass D ((W b:ℝ)*K)
  have hmaps : ∀ p∈Q,p%W b∈range (W b) := fun p _=>mem_range.mpr (Nat.mod_lt _ (W_pos b))
  have hlarge : (range (W b)).card • K <∑ p∈Q,1/(p:ℝ) := by
    simpa [nsmul_eq_mul] using hK
  obtain ⟨c,hc,hcK⟩ := exists_lt_sum_fiber_of_maps_to_of_nsmul_lt_sum hmaps hlarge
  let P := Q.filter fun p=>p%W b=c
  refine ⟨c,P,?_,hcK⟩
  intro p hp
  obtain ⟨hp,hc'⟩ := mem_filter.mp hp
  exact ⟨(hQ p hp).1,(hQ p hp).2,by
    change p%W b=c%W b
    rwa [Nat.mod_eq_of_lt (mem_range.mp hc)]⟩

/-- For every arbitrarily prescribed positive owner b>=2, every mass
target and every lower offset, a genuine integer greedy endpoint has
a packet of self-rough rejected marks whose only earlier blocker is b.
Even an owner-sensitive height-free capacity depending on b alone is
therefore impossible. The cutoff stays below sqrt(n). -/
theorem sole_owner_mass_unbounded (b : ℕ) (hb : 2≤b) (C : ℝ)
    (T H : ℕ) :
    ∃ n>H,∃ P : Finset ℕ, selected n b ∧
      (∀ q∈P,Nat.Prime q ∧ b<q ∧ T<b+2*q ∧ (b+2*q)*(b+2*q)≤n ∧
        q∣n-b ∧ q∣n-(b+2*q) ∧ ¬selected n (b+2*q) ∧
        (∀ p,Nat.Prime p→p*p≤b+2*q→¬p∣n-(b+2*q)) ∧
        (∀ a,a<b+2*q→selected n a→¬Nat.Coprime (n-(b+2*q)) (n-a)→a=b)) ∧
      C < ∑ q∈P,1/((b:ℝ)+2*(q:ℝ)) := by
  obtain ⟨c,P,hP,hC'⟩ := exists_common_residue_mass b (max b T) (3*C)
  let X := b+2*P.sup id+1
  have hX : b≤X := by unfold X; omega
  obtain ⟨n,hn,hr⟩ := crt_endpoint X (max H ((X+1)*(X+1))) (residue b c)
  have hnX : X<n := by
    have hh : X≤(X+1)*(X+1) := by nlinarith
    omega
  refine ⟨n,by omega,P,selected_owner hX hnX hr,?_,?_⟩
  · intro q hq
    have hqP := hP q hq
    have hbq : b<q := by omega
    have hqX : b+2*q≤X := by
      have h := le_sup (s:=P) (f:=id) hq
      change q≤P.sup id at h
      unfold X; omega
    obtain ⟨_,hqo,hqa,hrej,hrough,hsole⟩ := sole_owner_mark hb hqP.1 hbq hqX hnX hqP.2.2 hr
    have hh := Nat.mul_le_mul hqX hqX
    have hh' : X*X≤(X+1)*(X+1) := by gcongr <;> omega
    exact ⟨hqP.1,hbq,by omega,by omega,hqo,hqa,hrej,hrough,hsole⟩
  · have hterm : ∀ q∈P,(1:ℝ)/(3*q)≤1/((b:ℝ)+2*(q:ℝ)) := by
      intro q hq
      have hq' : (b:ℝ)≤q := by exact_mod_cast (show b≤q by have := (hP q hq).2.1; omega)
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    calc
      C < (1/3:ℝ)*(∑ q∈P,1/(q:ℝ)) := by linarith
      _ = ∑ q∈P,1/(3*(q:ℝ)) := by rw [mul_sum]; apply sum_congr rfl; intro q _; ring
      _ ≤ _ := sum_le_sum hterm

#print axioms sole_owner_mark
#print axioms exists_common_residue_mass
#print axioms sole_owner_mass_unbounded

end
end Erdos460.SoleOwnerMass
