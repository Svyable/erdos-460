import PrimeShellPath
import Mathlib.Order.Interval.Finset.Nat

/-!
# Finite sieve for a common endpoint

Choosing a most populated residue at each step leaves at most the product
of the individual survival fractions. The product can be made arbitrarily
small using only odd primes. The latter fact is proved with integer weights
and dyadic intervals, without analytic estimates on the distribution of primes.
-/

namespace PrimeShellPath
open Finset

private theorem sieve_step (T : Finset ℕ) {p : ℕ} (hp : 0 < p) :
    ∃ a : ℕ, (T.filter fun t => t % p ≠ a % p).card * p ≤ T.card * (p - 1) := by
  let counts (a : ℕ) := (T.filter fun t => t % p = a).card
  obtain ⟨a, ha, hmax⟩ := exists_max_image (range p) counts ⟨0, mem_range.mpr hp⟩
  have havg : T.card ≤ counts a * p := by
    calc
      T.card = ∑ i ∈ range p, counts i :=
        card_eq_sum_card_fiberwise (f := fun t => t % p)
          (fun t _ => mem_range.mpr (Nat.mod_lt t hp))
      _ ≤ ∑ _i ∈ range p, counts a := sum_le_sum hmax
      _ = counts a * p := by simp [Nat.mul_comm]
  have hsplit : counts a + (T.filter fun t => t % p ≠ a).card = T.card :=
    card_filter_add_card_filter_not _
  refine ⟨a, ?_⟩
  rw [Nat.mod_eq_of_lt (mem_range.mp ha), Nat.mul_sub, Nat.mul_one,
    ← hsplit, Nat.add_mul]
  omega

/-- A single choice of residue at each modulus covers all but the indicated
fraction of any prescribed finite target set. -/
theorem packet_sieve (P T : Finset ℕ) (hP : ∀ p ∈ P, 0 < p) :
    ∃ r : ℕ → ℕ,
      (T.filter (fun t => ∀ p ∈ P, t % p ≠ r p % p)).card * (∏ p ∈ P, p) ≤
        T.card * (∏ p ∈ P, (p - 1)) := by
  induction P using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert p P hp ih =>
    obtain ⟨r, hr⟩ := ih (fun q hq => hP q (mem_insert_of_mem hq))
    let U := T.filter fun t => ∀ q ∈ P, t % q ≠ r q % q
    obtain ⟨a, ha⟩ := sieve_step U (hP p (mem_insert_self _ _))
    let s (q : ℕ) := if q = p then a else r q
    have he : (T.filter fun t => ∀ q ∈ insert p P, t % q ≠ s q % q) =
        U.filter fun t => t % p ≠ a % p := by
      apply Finset.ext
      intro t
      simp only [U, mem_filter, forall_mem_insert]
      have hq : ∀ q ∈ P, s q = r q := by
        intro q h
        have hne : q ≠ p := fun e => hp (e ▸ h)
        exact ite_eq_right hne
      have hsp : s p = a := ite_eq_left rfl
      rw [hsp]
      exact ⟨fun h => ⟨⟨h.1, fun q hmem => by rw [← hq q hmem]; exact h.2.2 q hmem⟩, h.2.1⟩,
        fun h => ⟨h.1.1, h.2, fun q hmem => by rw [hq q hmem]; exact h.1.2 q hmem⟩⟩
    refine ⟨s, ?_⟩
    rw [he, prod_insert hp, prod_insert hp, ← Nat.mul_assoc]
    calc
      _ ≤ U.card * (p - 1) * (∏ q ∈ P, q) := Nat.mul_le_mul_right _ ha
      _ = U.card * (∏ q ∈ P, q) * (p - 1) := by ac_rfl
      _ ≤ T.card * (∏ q ∈ P, (q - 1)) * (p - 1) := Nat.mul_le_mul_right _ hr
      _ = _ := by ac_rfl

private def unsieved (N : ℕ) (P : Finset ℕ) :=
  (Ioc 0 N).filter fun m => ∀ p ∈ P, ¬ p ∣ m

private def mass (N : ℕ) (P : Finset ℕ) := ∑ m ∈ unsieved N P, N / m

/-- Division by p injects its multiples into the unsieved set and multiplies
their weights by at least p. -/
private theorem mass_step (N : ℕ) (P : Finset ℕ) {p : ℕ} (hp : 0 < p) :
    mass N P * (p - 1) ≤ mass N (insert p P) * p := by
  let D := (unsieved N P).filter fun m => p ∣ m
  let f (m : ℕ) := m / p
  have he (m : ℕ) (hm : m ∈ D) : p * f m = m :=
    Nat.mul_div_cancel' (mem_filter.mp hm).2
  have hi : Set.InjOn f ↑D := by
    intro a ha b hb hab
    exact (he a ha).symm.trans ((congrArg (p * ·) hab).trans (he b hb))
  have hmap (m : ℕ) (hm : m ∈ D) : f m ∈ unsieved N P := by
    obtain ⟨hs, hd⟩ := mem_filter.mp hm
    obtain ⟨hN, hq⟩ := mem_filter.mp hs
    obtain ⟨hm0, hmN⟩ := mem_Ioc.mp hN
    have hpm := Nat.le_of_dvd hm0 hd
    refine mem_filter.mpr ⟨mem_Ioc.mpr
      ⟨Nat.div_pos hpm hp, (Nat.div_le_self m p).trans hmN⟩, ?_⟩
    intro q hqP hdiv
    apply hq q hqP
    rw [← he m hm]
    exact dvd_mul_of_dvd_right hdiv p
  have hbound : (∑ m ∈ D, N / m) * p ≤ mass N P := by
    rw [sum_mul]
    calc
      _ ≤ ∑ m ∈ D, N / f m := by
        apply sum_le_sum
        intro m hm
        have hpos := (mem_Ioc.mp (mem_filter.mp (hmap m hm)).1).1
        apply (Nat.le_div_iff_mul_le hpos).mpr
        rw [Nat.mul_assoc, he m hm]
        exact Nat.div_mul_le_self _ _
      _ = ∑ u ∈ D.image f, N / u := (sum_image hi).symm
      _ ≤ mass N P := by
        apply sum_le_sum_of_subset
        intro u hu
        obtain ⟨m, hm, rfl⟩ := mem_image.mp hu
        exact hmap m hm
  have hfilter : ((unsieved N P).filter fun m => ¬ p ∣ m) = unsieved N (insert p P) := by
    apply Finset.ext
    intro m
    simp only [unsieved, mem_filter, forall_mem_insert]
    exact ⟨fun h => ⟨h.1.1, h.2, h.1.2⟩, fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩⟩
  have hsplit : (∑ m ∈ D, N / m) + mass N (insert p P) = mass N P := by
    unfold mass
    rw [← hfilter]
    exact sum_filter_add_sum_filter_not _ (fun m => p ∣ m) _
  rw [Nat.mul_sub, Nat.mul_one, ← hsplit, Nat.add_mul]
  omega

private theorem mass_product (N : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, 0 < p) :
    mass N ∅ * (∏ p ∈ P, (p - 1)) ≤ mass N P * (∏ p ∈ P, p) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
    have h := ih (fun q hq => hP q (mem_insert_of_mem hq))
    have hstep := mass_step N P (hP p (mem_insert_self _ _))
    rw [prod_insert hp, prod_insert hp]
    calc
      _ = mass N ∅ * (∏ q ∈ P, (q - 1)) * (p - 1) := by ac_rfl
      _ ≤ mass N P * (∏ q ∈ P, q) * (p - 1) := Nat.mul_le_mul_right _ h
      _ = mass N P * (p - 1) * (∏ q ∈ P, q) := by ac_rfl
      _ ≤ mass N (insert p P) * p * (∏ q ∈ P, q) := Nat.mul_le_mul_right _ hstep
      _ = _ := by ac_rfl

private theorem mass_double (N : ℕ) :
    2 * mass N ∅ + N ≤ mass (2 * N) ∅ := by
  have h0 (n : ℕ) : unsieved n ∅ = Ioc 0 n := by simp [unsieved]
  unfold mass
  rw [h0, h0, ← Ioc_union_Ioc_eq_Ioc (Nat.zero_le N) (show N ≤ 2 * N by omega),
    sum_union (Ioc_disjoint_Ioc_of_le (le_refl N))]
  apply Nat.add_le_add
  · rw [mul_sum]
    apply sum_le_sum
    intro m hm
    apply (Nat.le_div_iff_mul_le (mem_Ioc.mp hm).1).mpr
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self N m)
  · calc
      N = ∑ _m ∈ Ioc N (2 * N), 1 := by simp; omega
      _ ≤ _ := sum_le_sum fun m hm => by
        obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hm
        exact Nat.div_pos hhi (by omega)

private theorem dyadic_mass (k : ℕ) :
    k * 2 ^ k ≤ 2 * mass (2 ^ k) ∅ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.mul_comm (2 ^ k) 2]
    linarith only [ih, mass_double (2 ^ k)]

/-- A finite set of odd primes can make the sieve loss arbitrarily small.
Sieve the weighted interval through 2^(4K) by every prime in it. The only
remaining denominator is 1, so mass comparison gives the desired product. -/
theorem packet_density (K : ℕ) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 3 ≤ p) ∧
      K * (∏ p ∈ P, (p - 1)) ≤ ∏ p ∈ P, p := by
  let N : ℕ := 2 ^ (4 * K)
  have hN : 0 < N := pow_pos (by decide) _
  let P := (range (N + 1)).filter (fun p => p.Prime ∧ 3 ≤ p)
  have hP : ∀ p ∈ P, p.Prime ∧ 3 ≤ p := fun _ hp => (mem_filter.mp hp).2
  have h2 : 2 ∉ P := fun h => (by decide : ¬ 3 ≤ 2) (hP 2 h).2
  have hQ : ∀ p ∈ insert 2 P, 2 ≤ p := by
    intro p hp
    rcases mem_insert.mp hp with rfl | h
    · exact le_rfl
    · exact le_trans (by decide : 2 ≤ 3) (hP p h).2
  have hs : unsieved N (insert 2 P) = {1} := by
    apply Finset.ext
    intro m
    rw [mem_singleton]
    constructor
    · intro hm
      obtain ⟨hi, hnd⟩ := mem_filter.mp hm
      obtain ⟨hm0, hmN⟩ := mem_Ioc.mp hi
      by_contra hne
      have hp := Nat.minFac_prime hne
      have hle := Nat.minFac_le hm0
      have hge := hp.two_le
      apply hnd m.minFac _ (Nat.minFac_dvd _)
      by_cases he : m.minFac = 2
      · exact mem_insert.mpr (Or.inl he)
      · exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_range.mpr (by omega), hp, by omega⟩))
    · rintro rfl
      refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by decide, hN⟩, ?_⟩
      intro p hp hd
      have := Nat.le_of_dvd (by decide : 0 < 1) hd
      have := hQ p hp
      omega
  have he : mass N (insert 2 P) = N := by simp [mass, hs]
  have h := mass_product N (insert 2 P) (fun p hp => lt_of_lt_of_le (by decide) (hQ p hp))
  rw [prod_insert h2, prod_insert h2, he, show 2 - 1 = (1 : ℕ) by decide, one_mul] at h
  refine ⟨P, hP, ?_⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4 * N by omega)
  calc
    _ = 4 * K * N * (∏ p ∈ P, (p - 1)) := by ac_rfl
    _ ≤ 2 * mass N ∅ * (∏ p ∈ P, (p - 1)) := Nat.mul_le_mul_right _ (dyadic_mass (4 * K))
    _ = 2 * (mass N ∅ * (∏ p ∈ P, (p - 1))) := Nat.mul_assoc _ _ _
    _ ≤ 2 * (N * (2 * ∏ p ∈ P, p)) := Nat.mul_le_mul_left _ h
    _ = _ := by ring

end PrimeShellPath

#print axioms PrimeShellPath.packet_sieve
#print axioms PrimeShellPath.packet_density
