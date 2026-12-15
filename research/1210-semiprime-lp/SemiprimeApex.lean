import FiniteCore
import OwnerRounding

open scoped BigOperators

namespace Erdos1210.SemiprimeRounding

/-- The reciprocal offset weight. All arithmetic in the denominator is
natural-number arithmetic before the coercion to the reals. -/
noncomputable def reciprocalWeight (n m : ℕ) : ℝ := 1 / ((n - m : ℕ) : ℝ)

theorem reciprocalWeight_nonneg (n m : ℕ) :
    0 ≤ reciprocalWeight n m := by
  unfold reciprocalWeight
  positivity

/-- Genuine prime capacities imply the weaker owner-fibre capacities
when every item's designated owner is a prime divisor of that item. -/
theorem prime_feasible_implies_owner_capacity
    (S : Finset ℕ) (owner : ℕ → ℕ) (x : ℕ → ℝ)
    (hprime : ∀ m ∈ S, (owner m).Prime)
    (hdiv : ∀ m ∈ S, owner m ∣ m)
    (hx : ∀ m ∈ S, 0 ≤ x m)
    (hcap : ∀ p : ℕ, p.Prime →
      (∑ m ∈ S.filter (fun m => p ∣ m), x m) ≤ 1) :
    ∀ p ∈ S.image owner,
      (∑ m ∈ S.filter (fun m => owner m = p), x m) ≤ 1 := by
  classical
  intro p hp
  rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
  have hsub : S.filter (fun m => owner m = owner a) ⊆
      S.filter (fun m => owner a ∣ m) := by
    intro m hm
    obtain ⟨hmS, hmo⟩ := Finset.mem_filter.mp hm
    refine Finset.mem_filter.mpr ⟨hmS, ?_⟩
    have hd := hdiv m hmS
    simpa only [hmo] using hd
  calc
    (∑ m ∈ S.filter (fun m => owner m = owner a), x m) ≤
        ∑ m ∈ S.filter (fun m => owner a ∣ m), x m := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro m hm _
      exact hx m (Finset.mem_filter.mp hm).1
    _ ≤ 1 := hcap (owner a) (hprime a ha)

/-- Unconditional pointwise rounding for squarefree-semiprime items.
The owner capacity assumption is deliberately explicit. The next theorem
derives it from the original prime-capacity relaxation.

The returned set is a subset of the original family and is pairwise
coprime in the ordinary arithmetic sense. No matching-polytope theorem
or existence of an optimizing fractional point is assumed. -/
theorem semiprime_fractional_rounding_owner_capacity
    (n D : ℕ) (S : Finset ℕ) (p q : ℕ → ℕ) (x : ℕ → ℝ)
    (hD : D * D ≤ n)
    (hp : ∀ m ∈ S, (p m).Prime)
    (hq : ∀ m ∈ S, (q m).Prime)
    (hpq : ∀ m ∈ S, p m < q m)
    (hprod : ∀ m ∈ S, m = p m * q m)
    (hn : ∀ m ∈ S, m < n)
    (hx : ∀ m ∈ S, 0 ≤ x m)
    (hcap : ∀ a ∈ S.image p,
      (∑ m ∈ S.filter (fun m => p m = a), x m) ≤ 1) :
    ∃ T : Finset ℕ, T ⊆ S ∧ (T : Set ℕ).Pairwise Nat.Coprime ∧
      (∑ m ∈ S, reciprocalWeight n m * x m) ≤
        (∑ m ∈ T, reciprocalWeight n m) +
          ((S.image p).card : ℝ) / ((D + 1 : ℕ) : ℝ) := by
  classical
  let A : Finset ℕ := S.filter (fun m => n - m ≤ D)
  let B : Finset ℕ := S.filter (fun m => D < n - m)
  have hAS : A ⊆ S := Finset.filter_subset _ _
  have hBS : B ⊆ S := Finset.filter_subset _ _
  have hsubcap (R : Finset ℕ) (hRS : R ⊆ S)
      (a : ℕ) (ha : a ∈ S.image p) :
      (∑ m ∈ R.filter (fun m => p m = a), x m) ≤ 1 := by
    calc
      (∑ m ∈ R.filter (fun m => p m = a), x m) ≤
          ∑ m ∈ S.filter (fun m => p m = a), x m := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro m hm
          obtain ⟨hmR, hmp⟩ := Finset.mem_filter.mp hm
          exact Finset.mem_filter.mpr ⟨hRS hmR, hmp⟩
        · intro m hm _
          exact hx m (Finset.mem_filter.mp hm).1
      _ ≤ 1 := hcap a ha
  have hcapA : ∀ a ∈ A.image p,
      (∑ m ∈ A.filter (fun m => p m = a), x m) ≤ 1 := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨m, hm, rfl⟩
    exact hsubcap A hAS (p m) (Finset.mem_image_of_mem p (hAS hm))
  obtain ⟨T, hTA, hinj, hshort⟩ :=
    owner_class_rounding A p (reciprocalWeight n) x
      (fun m _ => reciprocalWeight_nonneg n m)
      (fun m hm => hx m (hAS hm)) hcapA
  have hTS : T ⊆ S := fun m hm => hAS (hTA hm)
  have hcop : (T : Set ℕ).Pairwise Nat.Coprime := by
    intro a ha b hb hab
    have haS : a ∈ S := hTS ha
    have hbS : b ∈ S := hTS hb
    have haShort : n - a ≤ D := (Finset.mem_filter.mp (hTA ha)).2
    have hbShort : n - b ≤ D := (Finset.mem_filter.mp (hTA hb)).2
    have hal : n - D ≤ p a * q a := by
      rw [← hprod a haS]
      omega
    have hbl : n - D ≤ p b * q b := by
      rw [← hprod b hbS]
      omega
    have han : p a * q a < n := by
      rw [← hprod a haS]
      exact hn a haS
    have hbn : p b * q b < n := by
      rw [← hprod b hbS]
      exact hn b hbS
    have hprodne : p a * q a ≠ p b * q b := by
      intro he
      exact hab ((hprod a haS).trans (he.trans (hprod b hbS).symm))
    have hownerne : p a ≠ p b := by
      intro he
      exact hab (hinj ha hb he)
    have hc := different_short_owners_coprime
      (hp a haS) (hq a haS) (hp b hbS) (hq b hbS)
      (hpq a haS) (hpq b hbS) hD hal han hbl hbn hprodne hownerne
    simpa only [← hprod a haS, ← hprod b hbS] using hc
  have hlongweight : ∀ m ∈ B,
      reciprocalWeight n m ≤ 1 / ((D + 1 : ℕ) : ℝ) := by
    intro m hm
    have hlt : D < n - m := (Finset.mem_filter.mp hm).2
    have hle : D + 1 ≤ n - m := by omega
    unfold reciprocalWeight
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hle)
  have hlong :
      (∑ m ∈ B, reciprocalWeight n m * x m) ≤
        ((S.image p).card : ℝ) / ((D + 1 : ℕ) : ℝ) := by
    have h := owner_tail_uniform B (S.image p) p (reciprocalWeight n) x
      (1 / ((D + 1 : ℕ) : ℝ))
      (fun m hm => Finset.mem_image_of_mem p (hBS hm))
      (fun m hm => hx m (hBS hm))
      (fun a ha => hsubcap B hBS a ha) (by positivity) hlongweight
    simpa only [div_eq_mul_inv, one_mul] using h
  have hsplit :
      (∑ m ∈ S, reciprocalWeight n m * x m) =
        (∑ m ∈ A, reciprocalWeight n m * x m) +
          ∑ m ∈ B, reciprocalWeight n m * x m := by
    symm
    simpa only [A, B, not_le] using
      Finset.sum_filter_add_sum_filter_not S (fun m => n - m ≤ D)
        (fun m => reciprocalWeight n m * x m)
  refine ⟨T, hTS, hcop, ?_⟩
  rw [hsplit]
  exact add_le_add hshort hlong

/-- Definition-faithful semiprime-only apex: feasibility is expressed using
every prime divisor, and the output uses ordinary pairwise coprimality. -/
theorem semiprime_fractional_rounding
    (n D : ℕ) (S : Finset ℕ) (p q : ℕ → ℕ) (x : ℕ → ℝ)
    (hD : D * D ≤ n)
    (hp : ∀ m ∈ S, (p m).Prime)
    (hq : ∀ m ∈ S, (q m).Prime)
    (hpq : ∀ m ∈ S, p m < q m)
    (hprod : ∀ m ∈ S, m = p m * q m)
    (hn : ∀ m ∈ S, m < n)
    (hx : ∀ m ∈ S, 0 ≤ x m)
    (hcap : ∀ a : ℕ, a.Prime →
      (∑ m ∈ S.filter (fun m => a ∣ m), x m) ≤ 1) :
    ∃ T : Finset ℕ, T ⊆ S ∧ (T : Set ℕ).Pairwise Nat.Coprime ∧
      (∑ m ∈ S, reciprocalWeight n m * x m) ≤
        (∑ m ∈ T, reciprocalWeight n m) +
          ((S.image p).card : ℝ) / ((D + 1 : ℕ) : ℝ) := by
  have hdiv : ∀ m ∈ S, p m ∣ m := by
    intro m hm
    exact ⟨q m, hprod m hm⟩
  have hc := prime_feasible_implies_owner_capacity S p x hp hdiv hx hcap
  exact semiprime_fractional_rounding_owner_capacity
    n D S p q x hD hp hq hpq hprod hn hx hc


/-- Every designated smaller prime belongs to the finite set of primes
at most the integer square root. This supplies the arithmetic count
independently of any prime-counting function convention. -/
theorem semiprime_owner_image_subset_small_primes
    (n : ℕ) (S : Finset ℕ) (p q : ℕ → ℕ)
    (hp : ∀ m ∈ S, (p m).Prime)
    (hpq : ∀ m ∈ S, p m < q m)
    (hprod : ∀ m ∈ S, m = p m * q m)
    (hn : ∀ m ∈ S, m < n) :
    S.image p ⊆ (Finset.range (Nat.sqrt n + 1)).filter Nat.Prime := by
  classical
  intro a ha
  rcases Finset.mem_image.mp ha with ⟨m, hm, rfl⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hp m hm⟩
  have hsq : p m * p m ≤ n := by
    calc
      p m * p m ≤ p m * q m :=
        Nat.mul_le_mul_left (p m) (le_of_lt (hpq m hm))
      _ = m := (hprod m hm).symm
      _ ≤ n := Nat.le_of_lt (hn m hm)
  exact Nat.lt_succ_of_le (Nat.le_sqrt.mpr hsq)

/-- Floor-square-root specialization of semiprime rounding. The loss is
the number of primes at most sqrt(n), divided by sqrt(n)+1, with sqrt
taken in the natural numbers. All hypotheses concern the original
family, prime divisibility, and nonnegative fractional weights. -/
theorem semiprime_fractional_rounding_sqrt
    (n : ℕ) (S : Finset ℕ) (p q : ℕ → ℕ) (x : ℕ → ℝ)
    (hp : ∀ m ∈ S, (p m).Prime)
    (hq : ∀ m ∈ S, (q m).Prime)
    (hpq : ∀ m ∈ S, p m < q m)
    (hprod : ∀ m ∈ S, m = p m * q m)
    (hn : ∀ m ∈ S, m < n)
    (hx : ∀ m ∈ S, 0 ≤ x m)
    (hcap : ∀ a : ℕ, a.Prime →
      (∑ m ∈ S.filter (fun m => a ∣ m), x m) ≤ 1) :
    ∃ T : Finset ℕ, T ⊆ S ∧ (T : Set ℕ).Pairwise Nat.Coprime ∧
      (∑ m ∈ S, reciprocalWeight n m * x m) ≤
        (∑ m ∈ T, reciprocalWeight n m) +
          (((Finset.range (Nat.sqrt n + 1)).filter Nat.Prime).card : ℝ) /
            ((Nat.sqrt n + 1 : ℕ) : ℝ) := by
  classical
  obtain ⟨T, hTS, hcop, hbound⟩ :=
    semiprime_fractional_rounding n (Nat.sqrt n) S p q x
      (Nat.sqrt_le n) hp hq hpq hprod hn hx hcap
  have hcardNat : (S.image p).card ≤
      ((Finset.range (Nat.sqrt n + 1)).filter Nat.Prime).card :=
    Finset.card_le_card
      (semiprime_owner_image_subset_small_primes n S p q hp hpq hprod hn)
  have hcard : ((S.image p).card : ℝ) ≤
      (((Finset.range (Nat.sqrt n + 1)).filter Nat.Prime).card : ℝ) := by
    exact_mod_cast hcardNat
  refine ⟨T, hTS, hcop, hbound.trans ?_⟩
  refine add_le_add le_rfl ?_
  exact div_le_div_of_nonneg_right hcard (Nat.cast_nonneg _)

#print axioms reciprocalWeight_nonneg
#print axioms prime_feasible_implies_owner_capacity
#print axioms semiprime_fractional_rounding_owner_capacity
#print axioms semiprime_fractional_rounding
#print axioms semiprime_owner_image_subset_small_primes
#print axioms semiprime_fractional_rounding_sqrt

end Erdos1210.SemiprimeRounding
