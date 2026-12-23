/-
Copyright 2026 Sven Hardy Benson.
Released under the MIT license as described in the file LICENSE.
-/
import research.ActualPacketDelay
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Data.Nat.GCD.BigOperators

open Finset
namespace Erdos460.RatioReversal
open Erdos460.Acquisition
open Erdos460.ActualPacketDelay (corePrime one_selected)

theorem mathlibPrime {p : ℕ} (hp : Acquisition.Prime p) : Nat.Prime p := by
  rw [Nat.prime_def_lt]
  refine ⟨hp.1,?_⟩
  intro m hm hd
  rcases hp.2 m hd with h|h
  · exact h
  · omega

theorem mod_of_dvd_sub {n a p : ℕ} (ha : a≤n) (h : p∣n-a) :
    n ≡ a [MOD p] := by
  have hh := (Nat.modEq_zero_iff_dvd.mpr h).add (Nat.ModEq.refl a)
  simpa [Nat.sub_add_cancel ha] using hh

theorem dvd_sub_of_mod {n a p : ℕ} (ha : a≤n) (h : n ≡ a [MOD p]) :
    p∣n-a :=
  Nat.modEq_zero_iff_dvd.mp (by simpa using h.sub ha le_rfl (Nat.ModEq.refl a))

theorem crt_large (Q : Finset ℕ) (hQ : ∀ p∈Q,Nat.Prime p) (r : ℕ→ℕ) (B : ℕ) :
    ∃ n, B<n ∧ ∀ p∈Q,n ≡ r p [MOD p] := by
  classical
  have hpair : (↑Q : Set ℕ).Pairwise (Function.onFun Nat.Coprime id) := by
    intro p hp q hq hne
    apply (hQ p hp).coprime_iff_not_dvd.mpr
    intro hd
    rcases (hQ q hq).eq_one_or_self_of_dvd p hd with hh|hh
    · exact (hQ p hp).ne_one hh
    · exact hne hh
  let z := Nat.chineseRemainderOfFinset r id Q (fun q hq => (hQ q hq).ne_zero) hpair
  let M := ∏ q∈Q,q
  have hM : 0<M := prod_pos (fun q hq => (hQ q hq).pos)
  let n := z.val+(B+2)*M
  refine ⟨n,by dsimp [n]; nlinarith,?_⟩
  intro p hp
  have hd : p∣(B+2)*M := dvd_mul_of_dvd_right (dvd_prod_of_mem id hp) _
  have hh := (z.property p hp).add (Nat.modEq_zero_iff_dvd.mpr hd)
  simpa [n,id] using hh

/-- Dirichlet supplies a large q for which v+2q has no prime factor ≤c.
We need no prime-pair conjecture: q ≡ −v modulo the product of small primes. -/
theorem prime_rough_sum (c v A : ℕ) (hv : Nat.Prime v) (hcv : c<v) :
    ∃ q, A<q ∧ Nat.Prime q ∧ ∀ p,Nat.Prime p → p≤c → ¬ p∣v+2*q := by
  classical
  let Q := (range (c+1)).filter Nat.Prime
  have hQ : ∀ p∈Q,Nat.Prime p := fun p hp => (mem_filter.mp hp).2
  let M := ∏ p∈Q,p
  have hM : 0<M := prod_pos (fun p hp => (hQ p hp).pos)
  let r : ℕ→ℕ := fun p => p-v%p
  obtain ⟨z,_,hz⟩ := crt_large Q hQ r 0
  have hcop : z.Coprime M := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    apply Nat.Coprime.symm
    apply (hQ p hp).coprime_iff_not_dvd.mpr
    intro hd
    have hpc : p≤c := by have := mem_range.mp (mem_filter.mp hp).1; omega
    have hvp : ¬p∣v := by
      intro h
      rcases hv.eq_one_or_self_of_dvd p h with h|h
      · exact (hQ p hp).ne_one h
      · omega
    have hmod : 0<v%p := by rw [Nat.dvd_iff_mod_eq_zero] at hvp; omega
    have hlt := Nat.mod_lt v (hQ p hp).pos
    have hh := hz p hp
    unfold Nat.ModEq at hh
    rw [Nat.mod_eq_zero_of_dvd hd] at hh
    have hrlt : r p<p := by dsimp [r]; omega
    rw [Nat.mod_eq_of_lt hrlt] at hh
    dsimp [r] at hh
    omega
  obtain ⟨q,hqA,hq,hqmod⟩ := Nat.forall_exists_prime_gt_and_modEq (A+c)
    (q:=M) (a:=z) hM.ne' hcop
  refine ⟨q,by omega,hq,?_⟩
  intro p hp hpc hd
  have hpQ : p∈Q := mem_filter.mpr ⟨mem_range.mpr (by omega),hp⟩
  have hpM : p∣M := dvd_prod_of_mem id hpQ
  have hqm := (hqmod.of_dvd hpM).trans (hz p hpQ)
  have hvp : ¬p∣v := by
    intro h
    rcases hv.eq_one_or_self_of_dvd p h with h|h
    · exact hp.ne_one h
    · omega
  have hmod : 0<v%p := by rw [Nat.dvd_iff_mod_eq_zero] at hvp; omega
  have hlt := Nat.mod_lt v hp.pos
  have hrlt : r p<p := by dsimp [r]; omega
  unfold Nat.ModEq at hqm
  rw [Nat.mod_eq_of_lt hrlt] at hqm
  have hmodsum : (q+v)%p=0 := by
    rw [Nat.add_mod,hqm]
    dsimp [r]
    rw [Nat.sub_add_cancel (by omega : v%p≤p),Nat.mod_self]
  have hh : p∣q+v := Nat.dvd_of_mod_eq_zero hmodsum
  have hdq : p∣q := by
    have h := Nat.dvd_sub hd hh
    rwa [show v+2*q-(q+v)=q by omega] at h
  rcases hq.eq_one_or_self_of_dvd p hdq with h|h
  · exact hp.ne_one h
  · omega

def special (t v q u p : ℕ) : Prop :=
  p=5 ∨ p=t ∨ p=v ∨ p=q ∨ p∣u

/-- Choose a residue missing the four protected offsets. -/
theorem avoid_four (p c a b : ℕ) (hp : 4<p) :
    ∃ r, ∀ x∈({1,c,a,b}:Finset ℕ), ¬r ≡ x [MOD p] := by
  classical
  let S := ({1,c,a,b}:Finset ℕ).image (·%p)
  have hcard : S.card≤4 := by
    apply card_image_le.trans
    calc
      ({1,c,a,b}:Finset ℕ).card ≤ ({c,a,b}:Finset ℕ).card+1 := card_insert_le _ _
      _ ≤ ({a,b}:Finset ℕ).card+1+1 := Nat.add_le_add_right (card_insert_le _ _) _
      _ ≤ ({b}:Finset ℕ).card+1+1+1 := by
        have hh := card_insert_le a ({b}:Finset ℕ)
        omega
      _ = 4 := by simp
  have hsub : ¬range p ⊆ S := by
    intro h
    have hh := card_le_card h
    rw [card_range] at hh
    omega
  obtain ⟨r,hr,hrS⟩ := not_subset.mp hsub
  have hrp := mem_range.mp hr
  refine ⟨r,?_⟩
  intro x hx h
  apply hrS
  unfold Nat.ModEq at h
  rw [Nat.mod_eq_of_lt hrp] at h
  exact mem_image.mpr ⟨x,hx,h.symm⟩

/-- The common CRT endpoint for the two protected owner slots and their
intermediate missed hit. All the residue promises refer to this same n. -/
theorem reversal_endpoint (t v q : ℕ) (ht : Nat.Prime t) (hv : Nat.Prime v)
    (hq : Nat.Prime q) (ht7 : 7≤t) (htv : t<v) (hvq : v+1<q)
    (hu : ∀ p,Nat.Prime p → p≤t+1 → ¬p∣v+2*q) :
    ∃ n, v+1+2*q<n ∧ n ≡ 3 [MOD 5] ∧ n ≡ v+1 [MOD q] ∧
      (∀ p,Nat.Prime p → p≤v+1+2*q → ¬special t v q (v+2*q) p → n ≡ 1 [MOD p]) ∧
      (∀ p,Nat.Prime p → p≤v+1+2*q → special t v q (v+2*q) p →
        p≠5 → p≠q → ∀ x∈({1,t+1,v+1,v+1+2*q}:Finset ℕ), ¬n ≡ x [MOD p]) := by
  classical
  let c := t+1
  let a := v+1
  let b := v+1+2*q
  let u := v+2*q
  let P := (range (b+1)).filter Nat.Prime
  have hP : ∀ p∈P,Nat.Prime p := fun p hp => (mem_filter.mp hp).2
  have hlarge : ∀ p, Nat.Prime p → special t v q u p → p≠5 → p≠q → 4<p := by
    intro p hp hs h5 hq'
    rcases hs with rfl|rfl|rfl|rfl|hd
    · contradiction
    · omega
    · omega
    · contradiction
    · by_contra! h
      exact hu p hp (by omega) hd
  have hex (p : ℕ) : ∃ r, (Nat.Prime p → special t v q u p → p≠5 → p≠q →
      ∀ x∈({1,c,a,b}:Finset ℕ), ¬r ≡ x [MOD p]) := by
    by_cases h : Nat.Prime p ∧ special t v q u p ∧ p≠5 ∧ p≠q
    · obtain ⟨r,hr⟩ := avoid_four p c a b (hlarge p h.1 h.2.1 h.2.2.1 h.2.2.2)
      exact ⟨r,fun _ _ _ _ => hr⟩
    · exact ⟨0,fun hp hs h5 hq' => False.elim (h ⟨hp,hs,h5,hq'⟩)⟩
  choose r hr using hex
  let f := fun p : ℕ => if p=5 then 3 else if p=q then a else if special t v q u p then r p else 1
  obtain ⟨n,hn,hnmod⟩ := crt_large P hP f b
  have hm (p : ℕ) (hp : Nat.Prime p) (hle : p≤b) : n ≡ f p [MOD p] :=
    hnmod p (mem_filter.mpr ⟨mem_range.mpr (by omega),hp⟩)
  have hq5 : q≠5 := by omega
  have h5 := hm 5 (by decide) (by dsimp [b]; omega)
  have hqm := hm q hq (by dsimp [b]; omega)
  refine ⟨n,hn,by simpa [f] using h5,by simpa [f,hq5] using hqm,?_,?_⟩
  · intro p hp hpb hs
    have h5p : p≠5 := fun he => hs (Or.inl he)
    have hqp : p≠q := fun he => hs (Or.inr (Or.inr (Or.inr (Or.inl he))))
    simpa [f,h5p,hqp,hs,u] using hm p hp hpb
  · intro p hp hpb hs h5p hqp x hx h
    have h' : n ≡ r p [MOD p] := by simpa [f,h5p,hqp,hs,u] using hm p hp hpb
    exact hr p hp hs h5p hqp x hx (h'.symm.trans h)

/-- A protected offset can only have divisors 5 or q below b. -/
theorem protected_small_divisor {t v q n x p : ℕ}
    (hn : v+1+2*q<n) (hx : x≤v+1+2*q)
    (hp : Nat.Prime p) (hpb : p≤v+1+2*q) (hdiv : p∣n-x)
    (hprotect : x∈({t+1,v+1,v+1+2*q}:Finset ℕ))
    (hfactor : ∀ p,Nat.Prime p → p∣x-1 → special t v q (v+2*q) p)
    (hother : ∀ p,Nat.Prime p → p≤v+1+2*q → ¬special t v q (v+2*q) p → n ≡ 1 [MOD p])
    (havoid : ∀ p,Nat.Prime p → p≤v+1+2*q → special t v q (v+2*q) p →
      p≠5 → p≠q → ∀ y∈({1,t+1,v+1,v+1+2*q}:Finset ℕ), ¬n ≡ y [MOD p]) :
    p=5 ∨ p=q := by
  by_contra! h
  have hmod := mod_of_dvd_sub (by omega) hdiv
  by_cases hs : special t v q (v+2*q) p
  · exact havoid p hp hpb hs h.1 h.2 x (mem_insert_of_mem hprotect) hmod
  · have h1 : x ≡ 1 [MOD p] := hmod.symm.trans (hother p hp hpb hs)
    have hx1 : 1≤x := by
      simp only [mem_insert,mem_singleton] at hprotect
      omega
    exact hs (hfactor p hp (dvd_sub_of_mod hx1 h1))

theorem factors_of_protected (t v q : ℕ) (ht : Nat.Prime t) (hv : Nat.Prime v)
    {x p : ℕ} (hx : x∈({t+1,v+1,v+1+2*q}:Finset ℕ)) (hp : Nat.Prime p)
    (hd : p∣x-1) : special t v q (v+2*q) p := by
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl
  · rw [Nat.add_sub_cancel] at hd
    rcases ht.eq_one_or_self_of_dvd p hd with h|h
    · exact False.elim (hp.ne_one h)
    · exact Or.inr (Or.inl h)
  · rw [Nat.add_sub_cancel] at hd
    rcases hv.eq_one_or_self_of_dvd p hd with h|h
    · exact False.elim (hp.ne_one h)
    · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (by simpa [show v+1+2*q-1=v+2*q by omega] using hd))))

lemma selected_from_single_label {n B x p : ℕ} (hn : B<n) (hx : x≤B)
    (hunique : ∀ l,Nat.Prime l → l≤B → l∣n-x → l=p)
    (hprev : ∀ d<x, selected n d → ¬p∣n-d) : selected n x := by
  apply (selected_greedy n x).mpr
  refine ⟨by omega,?_⟩
  intro d hd hs
  apply (coprime_iff_no_common_prime (by omega : 0<n-x)).mpr
  intro l hl hlx hld
  have hgap := Nat.dvd_sub hld hlx
  rw [show n-d-(n-x)=x-d by omega] at hgap
  have hle := Nat.le_of_dvd (by omega : 0<x-d) hgap
  have he := hunique l (mathlibPrime hl) (by omega) hlx
  subst l
  exact hprev d hd hs hld

theorem before_c_no_five {t v q n d : ℕ} (hn : v+1+2*q<n) (ht7 : 7≤t)
    (htv : t<v) (hvq : v+1<q) (hd : d<t+1)
    (hu : ∀ p,Nat.Prime p → p≤t+1 → ¬p∣v+2*q)
    (h5 : n ≡ 3 [MOD 5])
    (hother : ∀ p,Nat.Prime p → p≤v+1+2*q → ¬special t v q (v+2*q) p → n ≡ 1 [MOD p])
    (hs : selected n d) : ¬5∣n-d := by
  intro hdiv
  have hm := (mod_of_dvd_sub (by omega) hdiv).symm.trans h5
  have h3 : 3≤d := by
    by_contra! h
    unfold Nat.ModEq at hm
    rw [Nat.mod_eq_of_lt (by omega : d<5)] at hm
    norm_num at hm
    omega
  have he : d-1≡2 [MOD 5] := hm.sub (by omega) (by decide) (Nat.ModEq.refl 1)
  have hno : ¬5∣d-1 := by
    intro h
    unfold Nat.ModEq at he
    rw [Nat.mod_eq_zero_of_dvd h] at he
    omega
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (show d-1≠1 by omega)
  have hle := Nat.le_of_dvd (by omega : 0<d-1) hpd
  have hns : ¬special t v q (v+2*q) p := by
    intro hh
    rcases hh with rfl|rfl|rfl|rfl|hh
    · exact hno hpd
    · omega
    · omega
    · omega
    · exact hu p hp (by omega) hh
  have h1 := dvd_sub_of_mod (by omega : 1≤n) (hother p hp (by omega) hns)
  have hnd := Nat.dvd_sub h1 hpd
  rw [show n-1-(d-1)=n-d by omega] at hnd
  exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hnd h1
    (greedy_pairwise (selected_greedy n) hs (one_selected (by omega)) (by omega))

theorem reversal_at_endpoint (t v q n : ℕ) (ht : Nat.Prime t) (hv : Nat.Prime v)
    (hq : Nat.Prime q) (ht7 : 7≤t) (htv : t<v) (hvq : v+1<q)
    (ht5 : t%5=2) (hv5 : v%5=2)
    (hu : ∀ p,Nat.Prime p → p≤t+1 → ¬p∣v+2*q)
    (hn : v+1+2*q<n) (h5 : n ≡ 3 [MOD 5]) (hqmod : n ≡ v+1 [MOD q])
    (hother : ∀ p,Nat.Prime p → p≤v+1+2*q → ¬special t v q (v+2*q) p → n ≡ 1 [MOD p])
    (havoid : ∀ p,Nat.Prime p → p≤v+1+2*q → special t v q (v+2*q) p →
        p≠5 → p≠q → ∀ x∈({1,t+1,v+1,v+1+2*q}:Finset ℕ), ¬n ≡ x [MOD p]) :
    owner n (selected n) 5=t+1 ∧ owner n (selected n) q=v+1+2*q ∧
    5∣n-(v+1) ∧ q∣n-(v+1) ∧
    (∀ p,Nat.Prime p → p∣n-(v+1) → owner n (selected n) p<v+1 → p=5) := by
  let c := t+1
  let a := v+1
  let b := v+1+2*q
  have hq5 : q≠5 := by omega
  have h2other : ¬special t v q (v+2*q) 2 := by
    intro hs
    rcases hs with h|h|h|h|h
    · omega
    · omega
    · omega
    · omega
    · exact hu 2 (by decide) (by omega) h
  have hn2 : n ≡ 1 [MOD 2] := hother 2 (by decide) (by omega) h2other
  have hspecial x (hx : x∈({c,a,b}:Finset ℕ)) p (hp : Nat.Prime p) (hpb : p≤b)
      (hpx : p∣n-x) : p=5 ∨ p=q :=
    protected_small_divisor hn (by simp only [mem_insert,mem_singleton] at hx; omega)
      hp hpb hpx hx (fun l hl hd => factors_of_protected t v q ht hv hx hl hd) hother havoid
  have hcmod : c ≡ 3 [MOD 5] := by
    unfold Nat.ModEq
    dsimp [c]
    omega
  have hamod : a ≡ 3 [MOD 5] := by
    unfold Nat.ModEq
    dsimp [a]
    omega
  have h5c : 5∣n-c := dvd_sub_of_mod (by dsimp [c]; omega) (h5.trans hcmod.symm)
  have h5a : 5∣n-a := dvd_sub_of_mod (by dsimp [a]; omega) (h5.trans hamod.symm)
  have hqa : q∣n-a := dvd_sub_of_mod (by dsimp [a]; omega) hqmod
  have hqb : q∣n-b := by
    have hmod : b ≡ a [MOD q] := by
      unfold Nat.ModEq
      dsimp [a,b]
      rw [Nat.add_mod,Nat.mul_mod,Nat.mod_self,Nat.mul_zero,Nat.zero_mod,Nat.add_zero,Nat.mod_mod]
    exact dvd_sub_of_mod (by dsimp [b]; omega) (hqmod.trans hmod.symm)
  have hnotqc : ¬q∣n-c := by
    intro h
    have hh := (mod_of_dvd_sub (by dsimp [c]; omega) h).symm.trans hqmod
    unfold Nat.ModEq at hh
    rw [Nat.mod_eq_of_lt (by dsimp [c]; omega),Nat.mod_eq_of_lt hvq] at hh
    dsimp [c] at hh
    omega
  have hnot5b : ¬5∣n-b := by
    intro h
    have hm := (mod_of_dvd_sub (by dsimp [b]; omega) h).symm.trans h5
    have hh := hm.trans hamod.symm
    have hd : 5∣b-a := dvd_sub_of_mod (by dsimp [a,b]; omega) hh
    rw [show b-a=2*q by dsimp [a,b]; omega] at hd
    have hprime : Nat.Prime 5 := by decide
    rcases hprime.dvd_mul.mp hd with h|h
    · omega
    · rcases hq.eq_one_or_self_of_dvd 5 h with h|h
      · omega
      · exact hq5 h.symm
  have hcunique : ∀ p,Nat.Prime p → p≤b → p∣n-c → p=5 := by
    intro p hp hpb hd
    rcases hspecial c (by simp) p hp hpb hd with h|rfl
    · exact h
    · exact False.elim (hnotqc hd)
  have hcsel : selected n c :=
    selected_from_single_label hn (by dsimp [c,b]; omega) hcunique
      (fun d hd hs => before_c_no_five hn ht7 htv hvq hd hu h5 hother hs)
  have hac : c<a := by dsimp [a,c]; omega
  have hca : ¬selected n a := by
    intro hs
    exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1<5) h5a h5c
      (greedy_pairwise (selected_greedy n) hs hcsel hac.ne')
  have hoddq : q%2=1 := by
    have hnq : q≠2 := by omega
    exact hq.mod_two_eq_one_iff_ne_two.mpr hnq
  have hvodd : v%2=1 := hv.mod_two_eq_one_iff_ne_two.mpr (by omega)
  have hmid2 : 2∣n-(a+q) := by
    have hm : a+q ≡1 [MOD 2] := by
      unfold Nat.ModEq
      dsimp [a]
      omega
    exact dvd_sub_of_mod (by dsimp [a]; omega) (hn2.trans hm.symm)
  have hmid : ¬selected n (a+q) := by
    intro hs
    exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) hmid2
      (dvd_sub_of_mod (by omega) hn2)
      (greedy_pairwise (selected_greedy n) hs (one_selected (by omega)) (by dsimp [a]; omega))
  have hbunique : ∀ p,Nat.Prime p → p≤b → p∣n-b → p=q := by
    intro p hp hpb hd
    rcases hspecial b (by simp) p hp hpb hd with rfl|h
    · exact False.elim (hnot5b hd)
    · exact h
  have hqprev (d : ℕ) (hd : d<b) (hs : selected n d) : ¬q∣n-d := by
    intro h
    have hh := (mod_of_dvd_sub (by omega) h).symm.trans hqmod
    unfold Nat.ModEq at hh
    change d%q=a%q at hh
    rw [Nat.mod_eq_of_lt hvq] at hh
    have hdiv := Nat.mod_add_div d q
    have hlt : d/q<2 := by
      by_contra! h
      have he := Nat.mul_le_mul_left q h
      apply (not_le_of_gt hd)
      calc b = a+q*2 := by dsimp [a,b]; ring
        _ ≤ a+q*(d/q) := Nat.add_le_add_left he a
        _ = d := by simpa [hh] using hdiv
    have he : d/q=0 ∨ d/q=1 := Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.le_of_lt_succ hlt)
    rcases he with he|he
    · rw [he,Nat.mul_zero,hh,Nat.add_zero] at hdiv
      have heq : d=a := hdiv.symm
      exact hca (heq ▸ hs)
    · rw [he,Nat.mul_one,hh] at hdiv
      have heq : d=a+q := hdiv.symm
      exact hmid (heq ▸ hs)
  have hbsel : selected n b := selected_from_single_label hn le_rfl hbunique hqprev
  have hcown := (owner_spec (selected_greedy n) (corePrime (by decide : Nat.Prime 5))
    (by dsimp [c]; omega)).mpr ⟨hcsel,h5c⟩
  have hbown := (owner_spec (selected_greedy n) (corePrime hq) (by omega)).mpr ⟨hbsel,hqb⟩
  refine ⟨hcown,hbown,h5a,hqa,?_⟩
  intro p hp hpd ho
  obtain ⟨hsel,hdiv⟩ := (owner_spec (selected_greedy n) (corePrime hp) (by dsimp [a] at *; omega)).mp rfl
  have hgap := Nat.dvd_sub hdiv hpd
  rw [show n-owner n (selected n) p-(n-a)=a-owner n (selected n) p by dsimp [a] at *; omega] at hgap
  have hle := Nat.le_of_dvd (by dsimp [a] at *; omega : 0<a-owner n (selected n) p) hgap
  have hpb : p≤b := by dsimp [a,b] at *; omega
  rcases hspecial a (by simp) p hp hpb hpd with h|rfl
  · exact h
  · rw [hbown] at ho
    omega

/-- Arbitrarily strong reversal of the normalized chronological charge at
the last parity-eligible missed hit: its sole earlier blocker is 5. -/
theorem no_normalized_predecessor_contraction (K : ℕ) :
    ∃ n q a b c, Nat.Prime q ∧ a<q ∧ b=a+2*q ∧ c<a ∧ b<n ∧
      owner n (selected n) 5=c ∧ owner n (selected n) q=b ∧
      5∣n-a ∧ q∣n-a ∧
      (∀ p,Nat.Prime p → p∣n-a → owner n (selected n) p<a → p=5) ∧
      K*5*b<c*q := by
  obtain ⟨t,htgt,ht,htmod⟩ := Nat.forall_exists_prime_gt_and_modEq (15*K+7)
    (q:=5) (a:=2) (by decide) (by decide)
  obtain ⟨v,hvgt,hv,hvmod⟩ := Nat.forall_exists_prime_gt_and_modEq (t+1)
    (q:=5) (a:=2) (by decide) (by decide)
  obtain ⟨q,hqgt,hq,hu⟩ := prime_rough_sum (t+1) v (v+1) hv (by omega)
  obtain ⟨n,hn,h5,hqmod,hother,havoid⟩ := reversal_endpoint t v q ht hv hq (by omega) (by omega) hqgt hu
  obtain ⟨hc,hb,h5a,hqa,hunique⟩ := reversal_at_endpoint t v q n ht hv hq
    (by omega) (by omega) hqgt (by exact htmod) (by exact hvmod) hu hn h5 hqmod hother havoid
  refine ⟨n,q,v+1,v+1+2*q,t+1,hq,hqgt,rfl,by omega,hn,hc,hb,h5a,hqa,hunique,?_⟩
  calc
    K*5*(v+1+2*q) ≤ K*5*(3*q) := Nat.mul_le_mul_left _ (by omega)
    _ = (15*K)*q := by ring
    _ < (t+1)*q := Nat.mul_lt_mul_of_pos_right (by omega) hq.pos

#print axioms crt_large
#print axioms prime_rough_sum
#print axioms reversal_endpoint
#print axioms reversal_at_endpoint
#print axioms no_normalized_predecessor_contraction
end Erdos460.RatioReversal
