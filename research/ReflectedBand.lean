/-
Copyright 2026 Sven Hardy Benson
SPDX-License-Identifier: MIT
-/
import Finite

/-! A two-endpoint lower bound for the first prime band above a wheel. -/
open Finset
namespace Erdos460.ReflectedBand
noncomputable section
open scoped Classical

def band (D : ℕ) := (Ioc D (2*D)).filter Nat.Prime

def Clean (D n : ℕ) : Prop :=
  2*D < n ∧ (∀ q : ℕ, q.Prime → q ≤ D → q ∣ n) ∧
    ∀ p ∈ band D, ¬ p ∣ n

def lost (D n : ℕ) := (band D).filter fun p => ¬ Rough (n-p) p

def mass (D n : ℕ) : ℝ :=
  ∑ p ∈ band D, if Rough (n-p) p then 1/(p : ℝ) else 0

private theorem info {D p : ℕ} (hp : p ∈ band D) :
    D < p ∧ p ≤ 2*D ∧ p.Prime := by
  simp only [band, mem_filter, mem_Ioc] at hp
  exact ⟨hp.1.1, hp.1.2, hp.2⟩

private theorem blocker {D n p : ℕ} (hn : Clean D n) (hp : p ∈ lost D n) :
    (n-p).minFac ∈ band D ∧ (n-p).minFac < p := by
  obtain ⟨hp, bad⟩ := mem_filter.mp hp
  obtain ⟨lo, hi, prime⟩ := info hp
  have big := hn.1
  unfold Rough at bad
  push Not at bad
  obtain ⟨hne, q, hq, hd, hle⟩ := bad
  have hpr := Nat.minFac_prime hne
  have hdiv := Nat.minFac_dvd (n-p)
  have hlt : (n-p).minFac < p := by
    have h := (Nat.minFac_le_of_dvd hq.two_le hd).trans hle
    by_contra! hge
    rw [le_antisymm h hge] at hdiv
    exact hn.2.2 p hp ((Nat.dvd_sub_iff_left (by omega : p ≤ n) (dvd_refl p)).mp hdiv)
  have hgt : D < (n-p).minFac := by
    by_contra! hsmall
    have h := (Nat.dvd_sub_iff_right (by omega : p ≤ n)
      (hn.2.1 _ hpr hsmall)).mp hdiv
    exact hlt.ne ((Nat.prime_dvd_prime_iff_eq hpr prime).mp h)
  exact ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hgt, by omega⟩, hpr⟩, hlt⟩

private theorem uniqueSide {D n : ℕ} (hn : Clean D n) :
    Set.InjOn (fun p => (n-p).minFac) (lost D n : Set ℕ) := by
  intro p hp r hr he
  have h1 := info (mem_filter.mp (show p ∈ lost D n from hp)).1
  have h2 := info (mem_filter.mp (show r ∈ lost D n from hr)).1
  have h3 := info (blocker hn hp).1
  have h4 := hn.1
  change (n-p).minFac = (n-r).minFac at he
  have hd := Nat.minFac_dvd (n-r)
  rw [← he] at hd
  rcases lt_trichotomy p r with h | h | h
  · have hh := Nat.le_of_dvd (by omega : 0 < n-p-(n-r))
      (Nat.dvd_sub (Nat.minFac_dvd (n-p)) hd)
    omega
  · exact h
  · have hh := Nat.le_of_dvd (by omega : 0 < n-r-(n-p))
      (Nat.dvd_sub hd (Nat.minFac_dvd (n-p)))
    omega

/-- A blocker cannot occur on both sides of the reflection. -/
theorem disjoint_blockers {D n m : ℕ} (hD : 2 ≤ D) (hn : Clean D n) (hm : Clean D m)
    (mirror : ∀ q ∈ band D, q ∣ n+m) :
    Disjoint ((lost D n).image fun p => (n-p).minFac)
      ((lost D m).image fun p => (m-p).minFac) := by
  apply disjoint_left.mpr
  intro q h₁ h₂
  obtain ⟨p, hp, ep⟩ := mem_image.mp h₁
  obtain ⟨r, hr, er⟩ := mem_image.mp h₂
  have bp := blocker hn hp
  have br := blocker hm hr
  have dp := Nat.minFac_dvd (n-p)
  have dr := Nat.minFac_dvd (m-r)
  rw [ep] at bp dp
  rw [er] at br dr
  have ip := info (mem_filter.mp hp).1
  have ir := info (mem_filter.mp hr).1
  have iq := info bp.1
  have bn := hn.1
  have bm := hm.1
  have hsum : q ∣ p+r := by
    have h := Nat.dvd_sub (mirror q bp.1) (Nat.dvd_add dp dr)
    rwa [show n+m-(n-p+(m-r)) = p+r by omega] at h
  obtain ⟨k, hk⟩ := hsum
  have hk3 : k = 3 := by
    by_contra h
    rcases (show k ≤ 2 ∨ 4 ≤ k by omega) with h' | h'
    · have := Nat.mul_le_mul_left q h'
      omega
    · have := Nat.mul_le_mul_left q h'
      omega
  rw [hk3] at hk
  have op := ip.2.2.eq_two_or_odd
  have orr := ir.2.2.eq_two_or_odd
  have oq := iq.2.2.eq_two_or_odd.resolve_left (hD.trans_lt iq.1).ne'
  omega

private def succPrime (D q : ℕ) : ℕ :=
  if h : ((band D).filter (q < ·)).Nonempty then
    ((band D).filter (q < ·)).min' h else 0

private theorem step {D q p : ℕ} (hp : p ∈ band D) (h : q < p) :
    succPrime D q ∈ band D ∧ q < succPrime D q ∧ succPrime D q ≤ p := by
  have hmem : p ∈ (band D).filter (q < ·) := mem_filter.mpr ⟨hp,h⟩
  have hne : ((band D).filter (q < ·)).Nonempty := ⟨p,hmem⟩
  rw [succPrime, dite_eq_left hne]
  have z := mem_filter.mp (min'_mem _ hne)
  exact ⟨z.1,z.2,min'_le _ _ hmem⟩

private def owners (D n : ℕ) := (lost D n).image fun p => (n-p).minFac

private theorem charge {D n : ℕ} (hn : Clean D n) :
    (∑ p ∈ band D, 1/(p : ℝ)) ≤ mass D n +
      ∑ q ∈ owners D n, 1/(succPrime D q : ℝ) := by
  unfold mass owners
  rw [sum_image (uniqueSide hn)]
  unfold lost
  rw [sum_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  by_cases h : Rough (n-p) p
  · simp [h]
  · rw [ite_eq_right h, ite_eq_left h, zero_add]
    have b := blocker hn (show p ∈ lost D n from mem_filter.mpr ⟨hp,h⟩)
    have t := step hp b.2
    exact one_div_le_one_div_of_le (by exact_mod_cast (show 0 < succPrime D (n-p).minFac by omega))
      (by exact_mod_cast t.2.2)

/-- The two surviving harmonic masses pay for the whole band and a second
copy of its first prime. This bound is sharp even for a four-prime band. -/
theorem mirror_mass {D n m : ℕ} (hD : 2 ≤ D) (hn : Clean D n) (hm : Clean D m)
    (mirror : ∀ q ∈ band D, q ∣ n+m) (hne : (band D).Nonempty) :
    (∑ p ∈ band D, 1/(p : ℝ)) + 1/((band D).min' hne : ℝ) ≤ mass D n + mass D m := by
  let U := owners D n ∪ owners D m
  have witness (q : ℕ) (hq : q ∈ U) : q ∈ band D ∧ ∃ p ∈ band D, q < p := by
    rcases mem_union.mp hq with h | h
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      exact ⟨(blocker hn hp).1,p,(mem_filter.mp hp).1,(blocker hn hp).2⟩
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      exact ⟨(blocker hm hp).1,p,(mem_filter.mp hp).1,(blocker hm hp).2⟩
  have spec (q : ℕ) (hq : q ∈ U) : succPrime D q ∈ band D ∧ q < succPrime D q := by
    obtain ⟨p,hp,h⟩ := (witness q hq).2
    exact ⟨(step hp h).1,(step hp h).2.1⟩
  have inj : Set.InjOn (succPrime D) (U : Set ℕ) := by
    intro q hq r hr e
    rcases lt_trichotomy q r with h | h | h
    · have := (step (witness r hr).1 h).2.2
      have := (spec r hr).2
      omega
    · exact h
    · have := (step (witness q hq).1 h).2.2
      have := (spec q hq).2
      omega
  have sub : U.image (succPrime D) ⊆ (band D).erase ((band D).min' hne) := by
    intro x hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
    exact mem_erase.mpr ⟨(lt_of_le_of_lt (min'_le _ _ (witness q hq).1) (spec q hq).2).ne',
      (spec q hq).1⟩
  have budget := sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => 1/(p : ℝ))
    sub (by intros; positivity)
  rw [sum_image inj] at budget
  unfold U at budget
  rw [sum_union (show Disjoint (owners D n) (owners D m) from disjoint_blockers hD hn hm mirror)] at budget
  have split := add_sum_erase (band D) (fun p : ℕ => 1/(p : ℝ)) (min'_mem _ hne)
  linarith only [charge hn, charge hm, budget, split]

/-- Every surviving prime offset contributes to the actual forced sum. -/
theorem mass_le_weight {D n : ℕ} (hn : Clean D n) :
    mass D n ≤ weight n (roughSet n) := by
  let S := (band D).filter fun p => Rough (n-p) p
  have bounds (p : ℕ) (hp : p ∈ S) : 0 < p ∧ p < n := by
    have h := info (mem_filter.mp hp).1
    have := hn.1
    omega
  have sub : S.image (fun p => n-p) ⊆ roughSet n := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    have h := bounds p hp
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
    rw [show n-(n-p) = p by omega]
    exact (mem_filter.mp hp).2
  have inj : Set.InjOn (fun p => n-p) (S : Set ℕ) := by
    intro p hp q hq e
    have h := bounds p hp
    have h' := bounds q hq
    change n-p = n-q at e
    omega
  unfold weight
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (by intros; positivity))
  rw [sum_image inj]
  unfold mass
  rw [← sum_filter]
  apply le_of_eq
  apply sum_congr rfl
  intro p hp
  have h := bounds p hp
  rw [show n-(n-p) = p by omega]

/-- A reflected partner always exists. It may be arbitrarily far out. -/
theorem arbitrarily_late_partner {D n : ℕ} (hD : 2 ≤ D) (hn : Clean D n)
    (hne : (band D).Nonempty) (K : ℕ) :
    ∃ m ≥ K, Clean D m ∧ (∀ q ∈ band D, q ∣ n+m) ∧
      (∑ p ∈ band D, 1/(p : ℝ)) + 1/((band D).min' hne : ℝ) ≤
        mass D n + mass D m := by
  let T := (2*D).factorial * (n+K+2*D+1)
  have ht : n+K+2*D+1 ≤ T := by
    have hfac : 1 ≤ (2*D).factorial := Nat.factorial_pos _
    have := Nat.mul_le_mul_right (n+K+2*D+1) hfac
    simpa only [one_mul] using this
  have div (q : ℕ) (hq : q.Prime) (hs : q ≤ 2*D) : q ∣ T :=
    dvd_mul_of_dvd_left (Nat.dvd_factorial hq.pos hs) _
  have mirror (q : ℕ) (hq : q ∈ band D) : q ∣ n+(T-n) := by
    rw [Nat.add_sub_of_le (by omega : n ≤ T)]
    exact div q (info hq).2.2 (info hq).2.1
  have hm : Clean D (T-n) := by
    refine ⟨by omega, ?_, ?_⟩
    · intro q hq hs
      exact Nat.dvd_sub (div q hq (by omega)) (hn.2.1 q hq hs)
    · intro q hq hd
      exact hn.2.2 q hq ((Nat.dvd_add_iff_left hd).mpr (mirror q hq))
  exact ⟨T-n, by omega, hm, mirror, mirror_mass hD hn hm mirror hne⟩


/-! ### Which two-colour graphs occur?

Only the upper triangle q < p of the prime band is observable. Each arrow
is coloured by the endpoint at which its source blocks its target.
We record *all* eligible blockers, before taking a least prime factor.
-/

/-- At most one outgoing arrow per source, counting both colours together. -/
def Sparse (D : ℕ) (A : ℕ → ℕ → Bool → Prop) : Prop :=
  ∀ q ∈ band D, ∀ p ∈ band D, q < p → ∀ r ∈ band D, q < r →
    ∀ i j, A q p i → A q r j → p = r ∧ i = j

def Realizes (D : ℕ) (A : ℕ → ℕ → Bool → Prop) (x : Bool → ℕ) : Prop :=
  (∀ i, Clean D (x i)) ∧ (∀ q ∈ band D, q ∣ x true + x false) ∧
    ∀ q ∈ band D, ∀ p ∈ band D, q < p → ∀ i, A q p i ↔ q ∣ x i - p

private theorem oddBand {D p : ℕ} (hD : 2 ≤ D) (hp : p ∈ band D) : p % 2 = 1 :=
  (info hp).2.2.eq_two_or_odd.resolve_left (hD.trans_lt (info hp).1).ne'

private theorem hits {D n p q : ℕ} (hn : Clean D n) (hq : q ∈ band D)
    (hp : p ∈ band D) (lt : q < p) :
    q ∣ n-p ↔ p-q = n % q := by
  have a := (info hq).1
  have b := (info hp).2.1
  have c := hn.1
  rw [← Nat.modEq_iff_dvd' (by omega : p ≤ n)]
  change p % q = n % q ↔ _
  rw [Nat.mod_eq_sub_mod lt.le, Nat.mod_eq_of_lt (by omega : p-q < q)]

private theorem sparse_of_realizes {D : ℕ} {A : ℕ → ℕ → Bool → Prop} {x : Bool → ℕ}
    (hD : 2 ≤ D) (h : Realizes D A x) : Sparse D A := by
  intro q hq p hp hqp r hr hqr i j u v
  have e := (hits (h.1 i) hq hp hqp).mp ((h.2.2 q hq p hp hqp i).mp u)
  have f := (hits (h.1 j) hq hr hqr).mp ((h.2.2 q hq r hr hqr j).mp v)
  have a := info hq
  have b := info hp
  have c := info hr
  have oq := oddBand hD hq
  have op := oddBand hD hp
  have orr := oddBand hD hr
  have hd := h.2.1 q hq
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod] at hd
  have same : i = j := by
    by_contra hne
    have z : ((p-q)+(r-q)) % q = 0 := by
      rw [e,f]
      cases i <;> cases j
      · exact False.elim (hne rfl)
      · rw [Nat.add_comm]
        exact hd
      · exact hd
      · exact False.elim (hne rfl)
    by_cases ht : (p-q)+(r-q) < q
    · rw [Nat.mod_eq_of_lt ht] at z
      omega
    · rw [Nat.mod_eq_sub_mod (by omega : q ≤ (p-q)+(r-q)),
        Nat.mod_eq_of_lt (by omega : (p-q)+(r-q)-q < q)] at z
      omega
  subst j
  exact ⟨by omega, rfl⟩

/-- A residue that hits neither side. For q ≥ 5 take the even gap to an
odd multiple of 3. Its complementary gap is odd. -/
private theorem idle {D q : ℕ} (hD : 2 ≤ D) (hq : q ∈ band D) :
    ∃ d : ℕ, 0 < d ∧ d < q ∧ ∀ p ∈ band D, q < p → p-q ≠ d ∧ p-q ≠ q-d := by
  have a := (info hq).1
  have oq := oddBand hD hq
  by_cases h3 : q = 3
  · refine ⟨1, by omega, by omega, ?_⟩
    intro p hp lt
    have := oddBand hD hp
    have := (info hp).2.1
    omega
  have hn3 : q % 3 ≠ 0 := by
    intro h
    exact h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (info hq).2.2).mp
      (Nat.dvd_iff_mod_eq_zero.mpr h)).symm
  refine ⟨if q % 3 = 1 then 2 else 4, by split <;> omega, by split <;> omega, ?_⟩
  intro p hp lt
  have op := oddBand hD hp
  have hnp : p % 3 ≠ 0 := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (info hp).2.2).mp
      (Nat.dvd_iff_mod_eq_zero.mpr h)
    omega
  split <;> omega

private theorem code {D : ℕ} {A : ℕ → ℕ → Bool → Prop} (hD : 2 ≤ D)
    (h : Sparse D A) (q : ℕ) (hq : q ∈ band D) :
    ∃ d : Bool → ℕ, (∀ i, 0 < d i ∧ d i < q) ∧ d true + d false = q ∧
      ∀ p ∈ band D, q < p → ∀ i, A q p i ↔ p-q = d i := by
  have a := (info hq).1
  have oq := oddBand hD hq
  by_cases e : ∃ p ∈ band D, q < p ∧ ∃ i, A q p i
  · obtain ⟨p,hp,lt,i,hi⟩ := e
    have b := (info hp).2.1
    have op := oddBand hD hp
    refine ⟨fun j => if j = i then p-q else q-(p-q), ?_, ?_, ?_⟩
    · intro j
      by_cases same : j = i
      · simp only [ite_eq_left same]
        omega
      · simp only [ite_eq_right same]
        omega
    · cases i <;> simp <;> omega
    · intro r hr hqr j
      have orr := oddBand hD hr
      constructor
      · intro hj
        obtain ⟨rfl,rfl⟩ := h q hq p hp lt r hr hqr i j hi hj
        simp
      · intro eq
        by_cases same : j = i
        · simp only [ite_eq_left same] at eq
          have pr : p = r := by omega
          subst r
          subst j
          exact hi
        · simp only [ite_eq_right same] at eq
          omega
  · obtain ⟨d,hd,hlt,avoid⟩ := idle hD hq
    refine ⟨fun i => if i then d else q-d, ?_, by simp <;> omega, ?_⟩
    · intro i
      cases i <;> simp <;> omega
    · intro p hp lt i
      have no : ¬ A q p i := fun hi => e ⟨p,hp,lt,i,hi⟩
      have avo := avoid p hp lt
      cases i <;> simp [no, avo.1, avo.2]

private theorem liftDigits {D : ℕ} (K : ℕ) (d : ℕ → ℕ)
    (hd : ∀ q ∈ band D, 0 < d q ∧ d q < q) :
    ∃ n ≥ K, Clean D n ∧ ∀ q ∈ band D, n % q = d q := by
  let P := (Icc 2 (2*D)).filter Nat.Prime
  let f := fun q => if q ≤ D then 0 else d q
  have prime (q : ℕ) (hq : q ∈ P) : q.Prime := (mem_filter.mp hq).2
  obtain ⟨z,hz⟩ := Nat.chineseRemainderOfFinset f (fun q => q) P
    (fun q hq => (prime q hq).ne_zero) (by
      intro p hp q hq ne
      exact (prime p hp).coprime_iff_not_dvd.mpr
        (fun dvd => ne ((Nat.prime_dvd_prime_iff_eq (prime p hp) (prime q hq)).mp dvd)))
  let T := (2*D).factorial * (K+2*D+1)
  have ht : K+2*D+1 ≤ T := by
    have hfac : 1 ≤ (2*D).factorial := Nat.factorial_pos _
    simpa only [one_mul] using Nat.mul_le_mul_right (K+2*D+1) hfac
  have residues (q : ℕ) (hq : q.Prime) (le : q ≤ 2*D) :
      (z+T) % q = f q % q := by
    have div : q ∣ T := dvd_mul_of_dvd_left (Nat.dvd_factorial hq.pos le) _
    rw [Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp div, Nat.add_zero, Nat.mod_mod]
    exact hz q (mem_filter.mpr ⟨mem_Icc.mpr ⟨hq.two_le,le⟩,hq⟩)
  have big (q : ℕ) (hq : q ∈ band D) : (z+T) % q = d q := by
    rw [residues q (info hq).2.2 (info hq).2.1]
    simp only [f, ite_eq_right (not_le.mpr (info hq).1), Nat.mod_eq_of_lt (hd q hq).2]
  refine ⟨z+T, by omega, ⟨by omega, ?_, ?_⟩,big⟩
  · intro q hq le
    rw [Nat.dvd_iff_mod_eq_zero, residues q hq (by omega)]
    simp [f,le]
  · intro q hq
    rw [Nat.dvd_iff_mod_eq_zero, big q hq]
    exact (hd q hq).1.ne'

/-- Exact realization of the full two-colour blocker graph above any threshold.
No independence assumption is made about the survival of distinct targets. -/
theorem sparse_iff_realizable {D : ℕ} (hD : 2 ≤ D) (A : ℕ → ℕ → Bool → Prop) :
    Sparse D A ↔ ∀ K : ℕ, ∃ x : Bool → ℕ, (∀ i, K ≤ x i) ∧ Realizes D A x := by
  constructor
  · intro h K
    choose! d pos pair edges using code hD h
    have lifts (i : Bool) := liftDigits (D := D) K (fun q => d q i) (fun q hq => pos q hq i)
    choose x large clean digits using lifts
    refine ⟨x, large, clean, ?_, ?_⟩
    · intro q hq
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, digits true q hq, digits false q hq,
        pair q hq, Nat.mod_self]
    · intro q hq p hp lt i
      rw [hits (clean i) hq hp lt, digits i q hq]
      exact edges q hq p hp lt i
  · intro h
    obtain ⟨x, _, hx⟩ := h 0
    exact sparse_of_realizes hD hx

/-- Losing an offset is precisely having an incoming edge of its colour. -/
theorem loss_iff_incoming {D : ℕ} {A : ℕ → ℕ → Bool → Prop} {x : Bool → ℕ}
    (h : Realizes D A x) {p : ℕ} (hp : p ∈ band D) (i : Bool) :
    ¬ Rough (x i-p) p ↔ ∃ q ∈ band D, q < p ∧ A q p i := by
  constructor
  · intro bad
    have b := blocker (h.1 i) (show p ∈ lost D (x i) from mem_filter.mpr ⟨hp,bad⟩)
    exact ⟨_,b.1,b.2,(h.2.2 _ b.1 p hp b.2 i).mpr (Nat.minFac_dvd _)⟩
  · rintro ⟨q,hq,lt,edge⟩ rough
    have div := (h.2.2 q hq p hp lt i).mp edge
    rcases rough with one | rough
    · rw [one] at div
      exact (info hq).2.2.ne_one (Nat.eq_one_of_dvd_one div)
    · exact (not_lt_of_ge lt.le) (rough q (info hq).2.2 div)


/-- Each lost (prime,colour) requires a different, strictly earlier prime.
At the kth prime this says at most k-1 losses among the first 2k slots. -/
def PrefixBudget (D : ℕ) (E : Finset (ℕ × Bool)) : Prop :=
  ∀ p ∈ band D, (univ.filter fun t : ↥E => t.val.1 ≤ p).card ≤
    ((band D).filter (· < p)).card

private theorem budget_iff_matching {D : ℕ} {E : Finset (ℕ × Bool)}
    (valid : ∀ t ∈ E, t.1 ∈ band D) :
    PrefixBudget D E ↔ ∃ f : ↥E → ℕ, Function.Injective f ∧
      ∀ t, f t ∈ band D ∧ f t < t.val.1 := by
  let pool := fun t : ↥E => (band D).filter (· < t.val.1)
  have hall := all_card_le_biUnion_card_iff_existsInjective' pool
  constructor
  · intro h
    suffices ∀ s : Finset ↥E, s.card ≤ (s.biUnion pool).card by
      obtain ⟨f,inj,mem⟩ := hall.mp this
      exact ⟨f,inj,fun t => mem_filter.mp (mem t)⟩
    intro s
    rcases s.eq_empty_or_nonempty with he | hs
    · simp [he]
    obtain ⟨u,hu,top⟩ := exists_max_image s (fun t => t.val.1) hs
    refine le_trans (card_le_card ?_) ((h _ (valid _ u.property)).trans (card_le_card ?_))
    · intro t ht
      exact mem_filter.mpr ⟨mem_univ _,top t ht⟩
    · intro q hq
      exact mem_biUnion.mpr ⟨u,hu,hq⟩
  · rintro ⟨f,inj,mem⟩ p hp
    have h := hall.mpr ⟨f,inj,fun t => mem_filter.mpr (mem t)⟩
    refine le_trans (h _) (card_le_card ?_)
    intro q hq
    obtain ⟨t,ht,hqt⟩ := mem_biUnion.mp hq
    have hq' := mem_filter.mp (show q ∈ (band D).filter (· < t.val.1) from hqt)
    exact mem_filter.mpr ⟨hq'.1,lt_of_lt_of_le hq'.2 (mem_filter.mp ht).2⟩

/-- Complete classification after forgetting the blocker identities.
A binary loss pattern is realizable arbitrarily late iff every prefix
has strictly more surviving slots than lost slots. -/
theorem prefix_iff_realizable {D : ℕ} (hD : 2 ≤ D) (E : Finset (ℕ × Bool))
    (valid : ∀ t ∈ E, t.1 ∈ band D) :
    PrefixBudget D E ↔ ∀ K : ℕ, ∃ x : Bool → ℕ,
      (∀ i, K ≤ x i) ∧ (∀ i, Clean D (x i)) ∧ (∀ q ∈ band D, q ∣ x true + x false) ∧
      ∀ p ∈ band D, ∀ i, (p,i) ∈ E ↔ ¬ Rough (x i-p) p := by
  rw [budget_iff_matching valid]
  constructor
  · rintro ⟨f,inj,mem⟩ K
    let A := fun (q p : ℕ) (i : Bool) => ∃ t : ↥E, f t = q ∧ t.val = (p,i)
    have sparse : Sparse D A := by
      rintro q _ p _ _ r _ _ i j ⟨t,ht,et⟩ ⟨u,hu,eu⟩
      have eq : t = u := inj (ht.trans hu.symm)
      exact Prod.mk.inj (et.symm.trans ((congrArg Subtype.val eq).trans eu))
    obtain ⟨x,large,hx⟩ := (sparse_iff_realizable hD A).mp sparse K
    refine ⟨x,large,hx.1,hx.2.1,?_⟩
    intro p hp i
    rw [loss_iff_incoming hx hp i]
    constructor
    · intro h
      let t : ↥E := ⟨(p,i),h⟩
      exact ⟨f t,(mem t).1,(mem t).2,t,rfl,rfl⟩
    · rintro ⟨q,_,_,t,_,et⟩
      rw [← et]
      exact t.property
  · intro h
    obtain ⟨x,_,clean,mirror,pattern⟩ := h 0
    let A := fun (q p : ℕ) (i : Bool) => q ∣ x i-p
    have hx : Realizes D A x := ⟨clean,mirror,fun _ _ _ _ _ _ => Iff.rfl⟩
    have sparse := sparse_of_realizes hD hx
    have incoming (t : ↥E) : ∃ q ∈ band D, q < t.val.1 ∧ A q t.val.1 t.val.2 := by
      have hp := valid _ t.property
      exact (loss_iff_incoming hx hp t.val.2).mp ((pattern _ hp t.val.2).mp t.property)
    choose f hf lt edge using incoming
    refine ⟨f,?_,fun t => ⟨hf t,lt t⟩⟩
    intro t u eq
    have et := edge t
    rw [eq] at et
    have both := sparse _ (hf u) _ (valid _ t.property) (lt_of_eq_of_lt eq.symm (lt t))
      _ (valid _ u.property) (lt u) _ _ et (edge u)
    exact Subtype.ext (Prod.ext both.1 both.2)

end
end Erdos460.ReflectedBand
#print axioms Erdos460.ReflectedBand.disjoint_blockers
#print axioms Erdos460.ReflectedBand.mirror_mass
#print axioms Erdos460.ReflectedBand.mass_le_weight
#print axioms Erdos460.ReflectedBand.arbitrarily_late_partner
#print axioms Erdos460.ReflectedBand.sparse_iff_realizable
#print axioms Erdos460.ReflectedBand.loss_iff_incoming
#print axioms Erdos460.ReflectedBand.prefix_iff_realizable
