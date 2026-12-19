import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Positivity

/-! A partial wheel still transports prime offsets, with exactly the missing
prime residue classes removed. The rough condition is written literally to
keep this arithmetic lemma independently replayable. -/

namespace Erdos460.PuncturedWheel
open scoped BigOperators
open Nat

def Rough (m y : ℕ) : Prop :=
  m = 1 ∨ ∀ p : ℕ, p.Prime → p ∣ m → y < p

/-- If the reflected label is prime, only holes in the wheel can block it.
The hole test must be activated with the actual cutoff, not the wheel size. -/
theorem prime_reflection_iff {M Y h a : ℕ} {E : Finset ℕ}
    (hw : ∀ q : ℕ, q.Prime → q ≤ Y → q ∉ E → q ∣ M)
    (hM : Y + 1 < M) (hh : 0 < h) (hha : h < a) (haY : a ≤ Y) (ha : a.Prime) :
    Rough ((M - h) - (a - h)) (a - h) ↔
      ∀ q ∈ E, q.Prime → q ≤ a - h → ¬ q ∣ M - a := by
  rw [show M - h - (a - h) = M - a by omega]
  constructor
  · intro hr q _ hq hqa hqd
    rcases hr with he | hr
    · omega
    · exact (not_lt_of_ge hqa) (hr q hq hqd)
  · intro good
    right
    intro q hq hqd
    by_contra! hqa
    by_cases he : q ∈ E
    · exact good q he hq hqa hqd
    have hqM := hw q hq (by omega) he
    have hqa' : q ∣ a := by
      have hh := Nat.dvd_sub hqM hqd
      rw [show M - (M - a) = a by omega] at hh
      exact hh
    have eq := (Nat.prime_dvd_prime_iff_eq hq ha).mp hqa'
    omega

open Classical in
/-- Summing reflected prime survivors pays their true offset reciprocals,
injectively in the offset set of the actual endpoint. -/
theorem prime_reflection_mass {M Y h : ℕ} {E : Finset ℕ} (S : Finset ℕ)
    (hw : ∀ q : ℕ, q.Prime → q ≤ Y → q ∉ E → q ∣ M)
    (hM : Y + 1 < M) (hh : 0 < h)
    (hs : ∀ a ∈ S, h < a ∧ a ≤ Y ∧ a.Prime ∧
      ∀ q ∈ E, q.Prime → q ≤ a - h → ¬ q ∣ M - a) :
    (∑ a ∈ S, (1 : ℝ) / ((a - h : ℕ) : ℝ)) ≤
      ∑ d ∈ ((Finset.range (M - h)).filter
        (fun d => 0 < d ∧ Rough ((M - h) - d) d)), (1 : ℝ) / (d : ℝ) := by
  classical
  let e : ℕ → ℕ := fun a => a - h
  have hinj : Set.InjOn e ↑S := by
    intro a ha b hb eq
    have h₁ := (hs a ha).1
    have h₂ := (hs b hb).1
    dsimp [e] at eq
    omega
  have hsub : S.image e ⊆ (Finset.range (M - h)).filter
        (fun d => 0 < d ∧ Rough ((M - h) - d) d) := by
    intro d hd
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hha, haY, hp, good⟩ := hs a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp [e]; omega),
      by dsimp [e]; omega, (prime_reflection_iff hw hM hh hha haY hp).mpr good⟩
  calc
    _ = ∑ d ∈ S.image e, (1 : ℝ) / (d : ℝ) := by rw [Finset.sum_image hinj]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)

/-- Omission of the prime 2 cannot be ignored: an odd wheel centre
blocks every odd prime reflection as soon as its offset reaches two. -/
theorem parity_breaks_reflection (M h a : ℕ) (hM : M % 2 = 1)
    (ha : a % 2 = 1) (hha : h + 2 ≤ a) (haM : a + 1 < M) :
    ¬ Rough ((M - h) - (a - h)) (a - h) := by
  rw [show M - h - (a - h) = M - a by omega]
  rintro (he | hr)
  · omega
  · have hd : 2 ∣ M - a := by omega
    have hh := hr 2 Nat.prime_two hd
    omega

/-- The odd-centre lane has the opposite geometry: past twice the shift,
the reflected label is even, and all its odd factors must be holes. This
holds all the way out to twice the wheel size. -/
theorem odd_centre_survivor_smooth {M Y h a : ℕ} {E : Finset ℕ}
    (hM : M % 2 = 1) (haM : a + 1 < M) (haY : a ≤ 2 * Y)
    (hh : 2 * h ≤ a) (hd : 2 ≤ a - h)
    (hw : ∀ q : ℕ, q.Prime → q ≤ Y → q ∉ E → q ∣ M)
    (hr : Rough ((M - h) - (a - h)) (a - h)) :
    2 ∣ a ∧ ∀ q : ℕ, q.Prime → q ∣ a → q = 2 ∨ q ∈ E := by
  have hha : h ≤ a := by omega
  rw [show M - h - (a - h) = M - a by omega] at hr
  have hr' := hr.resolve_left (by omega)
  have he : 2 ∣ a := by
    by_contra hodd
    have h2 : 2 ∣ M - a := by omega
    have hh2 := hr' 2 Nat.prime_two h2
    omega
  refine ⟨he, ?_⟩
  intro q hq hqa
  by_cases hq2 : q = 2
  · exact Or.inl hq2
  · right
    by_contra hn
    have hqa2 : 2 * q ≤ a := by
      obtain ⟨k, hk⟩ := hqa
      have hk2 : 2 ≤ k := by
        by_contra! hkl
        have heq : a = q := by
          rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> simp_all
        have hqe : 2 ∣ q := heq ▸ he
        exact hq2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp hqe).symm
      rw [hk, Nat.mul_comm 2 q]
      exact Nat.mul_le_mul_left q hk2
    have hqm : q ∣ M := hw q hq (by omega) hn
    have hqa' := hr' q hq (Nat.dvd_sub hqm hqa)
    omega

/-- For a finite set of odd prime holes, CRT picks a reduced class
that simultaneously avoids every forbidden centre residue. -/
theorem exists_avoiding_class (M : ℕ) (E : Finset ℕ)
    (hE : ∀ q ∈ E, q.Prime ∧ 2 < q) :
    ∃ r < E.prod id, Nat.Coprime r (E.prod id) ∧
      ∀ a : ℕ, a ≤ M → a % E.prod id = r → ∀ q ∈ E, ¬ q ∣ M - a := by
  let f : ℕ → ℕ := fun q => if M % q = 1 then 2 else 1
  have hn : ∀ q ∈ E, id q ≠ 0 := fun q hq => (hE q hq).1.ne_zero
  have hc : Set.Pairwise (↑E : Set ℕ) (Function.onFun Nat.Coprime id) := by
    intro q hq p hp hqp
    exact ((hE q hq).1.coprime_iff_not_dvd).2
      (fun h => hqp ((Nat.prime_dvd_prime_iff_eq (hE q hq).1 (hE p hp).1).mp h))
  let r := Nat.chineseRemainderOfFinset f id E hn hc
  have hlt : r.1 < E.prod id := Nat.chineseRemainderOfFinset_lt_prod f id hn hc
  have hmod (q : ℕ) (hq : q ∈ E) : r.1 % q = f q := by
    have hf : f q < q := by
      have := (hE q hq).2
      dsimp [f]
      split <;> omega
    simpa only [id_eq, Nat.ModEq, Nat.mod_eq_of_lt hf] using r.2 q hq
  refine ⟨r.1, hlt, Nat.coprime_prod_right_iff.2 ?_, ?_⟩
  · intro q hq
    refine Nat.coprime_comm.mp ((hE q hq).1.coprime_iff_not_dvd.2 ?_)
    intro hd
    have hz := Nat.dvd_iff_mod_eq_zero.mp hd
    rw [hmod q hq] at hz
    dsimp [f] at hz
    split at hz <;> omega
  · intro a ha har q hq hd
    have hdQ : q ∣ E.prod id := by
      rw [← Finset.prod_erase_mul _ _ hq]
      exact dvd_mul_left q _
    have haqr : a ≡ r.1 [MOD q] :=
      (show a ≡ r.1 [MOD E.prod id] by
        rw [Nat.ModEq, har, Nat.mod_eq_of_lt hlt]).of_dvd hdQ
    have haqM := (Nat.modEq_iff_dvd' ha).mpr hd
    have heq : M % q = f q := by
      exact Eq.trans (haqM.symm.trans haqr : M % q = r.1 % q) (hmod q hq)
    dsimp [f] at heq
    split at heq <;> omega

open Classical in
/-- A finite family of prime classes with unbounded reciprocal partial sums
gives one uniform cutoff, even if the class chosen by the centre varies. -/
theorem uniform_reflected_mass {Q h : ℕ} {E : Finset ℕ}
    (hh : 0 < h)
    (hclasses : ∀ r < Q, Nat.Coprime r Q → ∀ C : ℝ, ∃ S : Finset ℕ,
      (∀ a ∈ S, h < a ∧ a.Prime ∧ a % Q = r) ∧
      C < ∑ a ∈ S, (1 : ℝ) / (a : ℝ)) :
    ∀ C : ℝ, ∃ B : ℕ, ∀ Y ≥ B, ∀ M : ℕ, Y + 1 < M →
      (∀ q : ℕ, q.Prime → q ≤ Y → q ∉ E → q ∣ M) →
      (∃ r < Q, Nat.Coprime r Q ∧ ∀ a : ℕ, a ≤ Y → a % Q = r →
        ∀ q ∈ E, q.Prime → ¬ q ∣ M - a) →
      C < ∑ d ∈ ((Finset.range (M - h)).filter
        (fun d => 0 < d ∧ Rough ((M - h) - d) d)), (1 : ℝ) / (d : ℝ) := by
  intro C
  let T := {r : Fin Q // Nat.Coprime r.1 Q}
  have hall (r : T) := hclasses r.1.1 r.1.2 r.2 C
  choose S hS hsum using hall
  let all := (Finset.univ : Finset T).biUnion S
  refine ⟨all.sup id, ?_⟩
  intro Y hY M hM hw ⟨r, hr, hcop, havoid⟩
  let i : T := ⟨⟨r, hr⟩, hcop⟩
  have hSall : ∀ a ∈ S i, a ≤ Y := by
    intro a ha
    exact (Finset.le_sup (f := id) (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ha⟩)).trans hY
  have hprime := prime_reflection_mass (S i) hw hM hh (fun a ha => by
    obtain ⟨hha, hp, hres⟩ := hS i a ha
    exact ⟨hha, hSall a ha, hp, fun q hq hqp _ => havoid a (hSall a ha) hres q hq hqp⟩)
  refine (hsum i).trans_le ((Finset.sum_le_sum ?_).trans hprime)
  intro a ha
  have hp : (0 : ℝ) < ((a - h : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt (hS i a ha).1
  exact one_div_le_one_div_of_le hp (by exact_mod_cast Nat.sub_le a h)

open Classical in
/-- For a fixed finite set of odd holes, the only analysis left is
reciprocal divergence of primes in each reduced class of their product. -/
theorem odd_punctures_uniform_mass {h : ℕ} (E : Finset ℕ)
    (hh : 0 < h) (hE : ∀ q ∈ E, q.Prime ∧ 2 < q)
    (hclasses : ∀ r < E.prod id, Nat.Coprime r (E.prod id) → ∀ C : ℝ, ∃ S : Finset ℕ,
      (∀ a ∈ S, h < a ∧ a.Prime ∧ a % E.prod id = r) ∧
      C < ∑ a ∈ S, (1 : ℝ) / (a : ℝ)) :
    ∀ C : ℝ, ∃ B : ℕ, ∀ Y ≥ B, ∀ M : ℕ, Y + 1 < M →
      (∀ q : ℕ, q.Prime → q ≤ Y → q ∉ E → q ∣ M) →
      C < ∑ d ∈ ((Finset.range (M - h)).filter
        (fun d => 0 < d ∧ Rough ((M - h) - d) d)), (1 : ℝ) / (d : ℝ) := by
  intro C
  obtain ⟨B, hB⟩ := uniform_reflected_mass (E := E) hh hclasses C
  refine ⟨B, fun Y hY M hM hw => hB Y hY M hM hw ?_⟩
  obtain ⟨r, hr, hcop, hav⟩ := exists_avoiding_class M E hE
  exact ⟨r, hr, hcop, fun a ha hres q hq _ => hav a (by omega) hres q hq⟩

-- One omitted prime, with its activation exactly at the offset boundary.
example : Rough 15 2 := by
  right
  intro q hq hd
  by_contra! hle
  have hq2 : q = 2 := by
    have := hq.two_le
    omega
  subst q
  exact (by decide : ¬ 2 ∣ 15) hd

example : ¬ Rough 15 3 := by
  rintro (he | hp)
  · omega
  · exact (by decide : ¬ 3 < 3) (hp 3 (by decide) (by decide))

-- The positive-shift hypothesis cannot be replaced by a weak inequality.
example : ¬ Rough (30 - 5) (5 - 0) := by
  rintro (he | hp)
  · omega
  · exact (by decide : ¬ 5 < 5) (hp 5 (by decide) (by decide))

end Erdos460.PuncturedWheel

#print axioms Erdos460.PuncturedWheel.prime_reflection_iff
#print axioms Erdos460.PuncturedWheel.prime_reflection_mass
#print axioms Erdos460.PuncturedWheel.parity_breaks_reflection

#print axioms Erdos460.PuncturedWheel.uniform_reflected_mass

#print axioms Erdos460.PuncturedWheel.exists_avoiding_class

#print axioms Erdos460.PuncturedWheel.odd_punctures_uniform_mass

#print axioms Erdos460.PuncturedWheel.odd_centre_survivor_smooth
