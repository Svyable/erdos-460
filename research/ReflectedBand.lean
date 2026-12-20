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

end
end Erdos460.ReflectedBand
#print axioms Erdos460.ReflectedBand.disjoint_blockers
#print axioms Erdos460.ReflectedBand.mirror_mass
#print axioms Erdos460.ReflectedBand.mass_le_weight
#print axioms Erdos460.ReflectedBand.arbitrarily_late_partner
