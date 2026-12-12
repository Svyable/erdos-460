import OwnerWheel
import Mathlib.Data.Nat.Log
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic

set_option warningAsError true

namespace Erdos460.HalfRough
open scoped BigOperators

/-- A positive owner pays for a far target using its share of the binary
height of the endpoint. No constant reuse bound is assumed. -/
def FarOwner (n b p : ℕ) : Prop :=
  OwnerTarget n b p ∧ Nat.log 2 n * b ≤ Nat.log 2 p * (b + 2*p)

noncomputable def offsetReciprocal (a : ℕ) : ℝ := 1 / (a : ℝ)

private theorem coprime_prod (p : ℕ) (P : Finset ℕ)
    (h : ∀ q ∈ P, Nat.Coprime p q) :
    Nat.Coprime p (∏ q ∈ P, q) := by
  classical
  revert h
  induction P using Finset.induction_on with
  | empty => simp
  | @insert q P hq ih =>
    intro h
    rw [Finset.prod_insert hq]
    exact (h q (by simp)).mul_right
      (ih (fun r hr => h r (Finset.mem_insert_of_mem hr)))

/-- Distinct prime factors of one mark have a genuine product budget. -/
theorem distinct_prime_product_dvd (m : ℕ) (P : Finset ℕ)
    (h : ∀ p ∈ P, p.Prime ∧ p ∣ m) : (∏ p ∈ P, p) ∣ m := by
  classical
  revert h
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
    intro h
    have hprime := (h p (by simp)).1
    have htail : ∀ q ∈ P, q.Prime ∧ q ∣ m :=
      fun q hq => h q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ P, q) := by
      apply coprime_prod
      intro q hq
      apply (Nat.coprime_primes hprime (htail q hq).1).mpr
      intro he
      subst q
      exact hp hq
    rw [Finset.prod_insert hp]
    exact hcop.mul_dvd_of_dvd_of_dvd (h p (by simp)).2 (ih htail)

private theorem pow_sum_le_prod (P : Finset ℕ) (k : ℕ → ℕ)
    (h : ∀ p ∈ P, 2 ^ k p ≤ p) :
    2 ^ (∑ p ∈ P, k p) ≤ ∏ p ∈ P, p := by
  classical
  revert h
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
    intro h
    rw [Finset.sum_insert hp, Finset.prod_insert hp, pow_add]
    exact Nat.mul_le_mul (h p (by simp))
      (ih (fun q hq => h q (Finset.mem_insert_of_mem hq)))

/-- Logarithmic spending is charged once per distinct witness prime. -/
theorem owner_height_budget {n b : ℕ} (P : Finset ℕ)
    (hb : b < n) (h : ∀ p ∈ P, OwnerTarget n b p) :
    (∑ p ∈ P, Nat.log 2 p) ≤ Nat.log 2 n := by
  have hprod := distinct_prime_product_dvd (n-b) P
    (fun p hp => ⟨(h p hp).1, (h p hp).2.2.2.1⟩)
  have hpow := pow_sum_le_prod P (Nat.log 2)
    (fun p hp => Nat.pow_log_le_self 2 (h p hp).1.ne_zero)
  have hn : n ≠ 0 := by omega
  apply (Nat.le_log_iff_pow_le (by decide : 1 < (2:ℕ)) hn).mpr
  exact hpow.trans ((Nat.le_of_dvd (Nat.sub_pos_of_lt hb) hprod).trans (Nat.sub_le n b))

/-- All far witnesses on one owner cost at most that owner's own reciprocal.
The set may contain witnesses at arbitrarily different scales. -/
theorem far_owner_tariff {n b : ℕ} (P : Finset ℕ)
    (hb : 0 < b) (hbn : b < n) (h : ∀ p ∈ P, FarOwner n b p) :
    (∑ p ∈ P, offsetReciprocal (b+2*p)) ≤ offsetReciprocal b := by
  have hsum := owner_height_budget P hbn (fun p hp => (h p hp).1)
  have hNnat : 0 < Nat.log 2 n := Nat.log_pos (by decide) (by omega)
  have hN : 0 < (Nat.log 2 n : ℝ) := by exact_mod_cast hNnat
  have hbR : 0 < (b : ℝ) := by exact_mod_cast hb
  have hden : 0 < (Nat.log 2 n : ℝ) * (b : ℝ) := mul_pos hN hbR
  have hterm : ∀ p ∈ P, offsetReciprocal (b+2*p) ≤
      (Nat.log 2 p : ℝ) / ((Nat.log 2 n : ℝ) * (b : ℝ)) := by
    intro p hp
    unfold offsetReciprocal
    have ha : 0 < ((b+2*p : ℕ) : ℝ) := by exact_mod_cast (show 0 < b+2*p by omega)
    apply (div_le_div_iff₀ ha hden).mpr
    have hf : (Nat.log 2 n : ℝ) * (b : ℝ) ≤
        (Nat.log 2 p : ℝ) * ((b+2*p : ℕ) : ℝ) := by exact_mod_cast (h p hp).2
    simpa only [one_mul] using hf
  calc
    (∑ p ∈ P, offsetReciprocal (b+2*p)) ≤
        ∑ p ∈ P, (Nat.log 2 p : ℝ) / ((Nat.log 2 n : ℝ) * (b : ℝ)) :=
      Finset.sum_le_sum hterm
    _ = ((∑ p ∈ P, Nat.log 2 p : ℕ) : ℝ) /
        ((Nat.log 2 n : ℝ) * (b : ℝ)) := by
      simp only [Nat.cast_sum, Finset.sum_div]
    _ ≤ (Nat.log 2 n : ℝ) / ((Nat.log 2 n : ℝ) * (b : ℝ)) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hsum) hden.le
    _ = offsetReciprocal b := by
      unfold offsetReciprocal
      field_simp [ne_of_gt hN, ne_of_gt hbR]

/-- Even if more than one owner can witness a rejection, the union of
far targets costs at most the sum of the actual owners. -/
theorem far_cover_tariff {n : ℕ} (O R : Finset ℕ) (P : ℕ → Finset ℕ)
    (hO : ∀ b ∈ O, 0 < b ∧ b < n)
    (hP : ∀ b ∈ O, ∀ p ∈ P b, FarOwner n b p)
    (hR : ∀ a ∈ R, ∃ b ∈ O, ∃ p ∈ P b, a = b+2*p) :
    (∑ a ∈ R, offsetReciprocal a) ≤ ∑ b ∈ O, offsetReciprocal b := by
  classical
  let rows : Finset (Sigma (fun _ : ℕ => ℕ)) := O.sigma P
  let target : (Sigma (fun _ : ℕ => ℕ)) → ℕ := fun r => r.1+2*r.2
  have hsub : R ⊆ rows.image target := by
    intro a ha
    obtain ⟨b,hb,p,hp,he⟩ := hR a ha
    exact Finset.mem_image.mpr ⟨⟨b,p⟩, Finset.mem_sigma.mpr ⟨hb,hp⟩, he.symm⟩
  calc
    (∑ a ∈ R, offsetReciprocal a) ≤ ∑ a ∈ rows.image target, offsetReciprocal a :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ => by unfold offsetReciprocal; positivity)
    _ ≤ ∑ r ∈ rows, offsetReciprocal (target r) := by
      apply Finset.sum_image_le_of_nonneg
      intro a _
      unfold offsetReciprocal
      positivity
    _ = ∑ b ∈ O, ∑ p ∈ P b, offsetReciprocal (b+2*p) := by
      exact Finset.sum_sigma O P (fun r => offsetReciprocal (target r))
    _ ≤ ∑ b ∈ O, offsetReciprocal b :=
      Finset.sum_le_sum (fun b hb => far_owner_tariff (P b) (hO b hb).1 (hO b hb).2 (hP b hb))

noncomputable def selectedOffsets (n : ℕ) (B : ℕ → Prop) : Finset ℕ := by
  classical
  exact (Finset.range n).filter B

noncomputable def farPrimes (n b : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range n).filter (FarOwner n b)

/-- Direct connection to the strict greedy predicate, not a free owner map.
The total far rejection cost is bounded by full selected weight. -/
theorem greedy_far_tariff {anchor : Bool} {n : ℕ} {B : ℕ → Prop}
    (g : Greedy anchor n B) (R : Finset ℕ)
    (hR : ∀ a ∈ R, ∃ b p, B b ∧ FarOwner n b p ∧ a=b+2*p) :
    (∑ a ∈ R, offsetReciprocal a) ≤
      ∑ b ∈ selectedOffsets n B, offsetReciprocal b := by
  classical
  apply far_cover_tariff (selectedOffsets n B) R (farPrimes n)
  · intro b hb
    have hs : B b := (Finset.mem_filter.mp hb).2
    exact ⟨((g b).mp hs).1, ((g b).mp hs).2.1⟩
  · intro b _ p hp
    exact (Finset.mem_filter.mp hp).2
  · intro a ha
    obtain ⟨b,p,hb,hfar,he⟩ := hR a ha
    have hbn := ((g b).mp hb).2.1
    have htarget := hfar.1.2.2.1
    have hpn : p < n := by omega
    exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hbn,hb⟩,
      p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpn,hfar⟩,he⟩

/-- Every remaining quarter-rough rejection above the wheel has a real
selected predecessor in the height-dependent near region. -/
theorem quarter_no_far_is_near {n a Y : ℕ} {B : ℕ → Prop}
    (g : Greedy true n B) (he : n % 2 = 0) (ha : 8 ≤ a)
    (han : a < n) (hc : Quarter n a)
    (hcap : ∀ p, p.Prime → p ∣ n → p ≤ Y) (hY : 3*Y < a)
    (hmiss : ¬ B a)
    (hno : ¬ ∃ b p, B b ∧ FarOwner n b p ∧ a=b+2*p) :
    ∃ b p, B b ∧ OwnerTarget n b p ∧ a=b+2*p ∧ 2*b<a ∧
      Nat.log 2 p * a < Nat.log 2 n * b := by
  obtain ⟨b,p,hb,hT,hshape,hhalf⟩ :=
    (primorial_owner_transfer g he ha han hc hcap hY).mp hmiss
  refine ⟨b,p,hb,hT,hshape,hhalf,?_⟩
  by_contra! h
  apply hno
  exact ⟨b,p,hb,⟨hT, by rwa [← hshape]⟩,hshape⟩

#print axioms distinct_prime_product_dvd
#print axioms owner_height_budget
#print axioms far_owner_tariff
#print axioms far_cover_tariff
#print axioms greedy_far_tariff
#print axioms quarter_no_far_is_near
end Erdos460.HalfRough
