module

public import Finite

@[expose] public section

open scoped BigOperators

set_option autoImplicit false

namespace RoughParityShadow

/-- A finite rough offset, in the normalization of Erdős 460(iii). -/
def Rough (n a : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ≤ a → ¬ p ∣ n - a

/-- One mismatched prime turns the finite negative-unit pattern into powers of two. -/
theorem rough_iff_succ_power_two {n a : ℕ} (ha : 0 < a) (han : a < n)
    (he : n % 2 = 0) (hneg : ∀ p : ℕ, p.Prime → p ≤ a → p ≠ 2 → p ∣ n + 1) :
    Rough n a ↔ ∃ k : ℕ, a + 1 = 2 ^ k := by
  have hsum : (n - a) + (a + 1) = n + 1 := by omega
  have hodd : ∀ (p : ℕ), p.Prime → p ≤ a → p ≠ 2 →
      (p ∣ n - a ↔ p ∣ a + 1) := by
    intro p hp hpa hp2
    have htotal : p ∣ (n - a) + (a + 1) := hsum ▸ hneg p hp hpa hp2
    exact ⟨fun h => (Nat.dvd_add_iff_right h).mpr htotal,
      fun h => (Nat.dvd_add_iff_left h).mpr htotal⟩
  constructor
  · intro hr
    rcases eq_or_lt_of_le (show 1 ≤ a by omega) with h1 | h2
    · exact ⟨1, by omega⟩
    have hnot : ¬ 2 ∣ n - a := hr 2 Nat.prime_two (by omega)
    have hae : (a + 1) % 2 = 0 := by
      rw [Nat.dvd_iff_mod_eq_zero] at hnot
      omega
    refine (Nat.eq_two_pow_or_exists_odd_prime_and_dvd (a + 1)).resolve_right ?_
    rintro ⟨p, hp, hd, k, hk⟩
    have hple := Nat.le_of_dvd (show 0 < a + 1 by omega) hd
    have hpa : p ≤ a := by omega
    exact hr p hp hpa ((hodd p hp hpa (by omega)).mpr hd)
  · rintro ⟨k, hk⟩ p hp hpa hd
    by_cases hp2 : p = 2
    · subst p
      have hk0 : k ≠ 0 := by
        rintro rfl
        simp at hk
        omega
      have hdiv : 2 ∣ a + 1 := by
        rw [hk]
        exact dvd_pow_self 2 hk0
      rw [Nat.dvd_iff_mod_eq_zero] at hdiv hd
      omega
    · have hd' := (hodd p hp hpa hp2).mp hd
      rw [hk] at hd'
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hd'))

/-- The sum of any finite selection of offsets of the form `2^(k+1)-1` is at most two. -/
theorem power_offsets_finite_sum_le_two (s : Finset ℕ) :
    (∑ k ∈ s, 1 / ((2 : ℝ) ^ (k + 1) - 1)) ≤ 2 := by
  calc
    _ ≤ ∑ k ∈ s, (1 / 2 : ℝ) ^ k := by
      apply Finset.sum_le_sum
      intro k _
      have hp : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      have hl : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) - 1 := by
        rw [pow_succ]
        linarith
      rw [div_pow, one_pow]
      exact one_div_le_one_div_of_le (by positivity) hl
    _ ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ k :=
      Summable.sum_le_tsum s (fun k _ => by positivity) summable_geometric_two
    _ = 2 := tsum_geometric_two

/-- The entire finite shadow, not just a pointwise offset test, has uniformly bounded mass. -/
theorem rough_prefix_le_two {n y : ℕ} (hy : y < n) (he : n % 2 = 0)
    (hneg : ∀ p : ℕ, p.Prime → p ≤ y → p ≠ 2 → p ∣ n + 1)
    (s : Finset ℕ) (hs : ∀ a ∈ s, 0 < a ∧ a ≤ y ∧ Rough n a) :
    (∑ a ∈ s, 1 / (a : ℝ)) ≤ 2 := by
  let f (a : ℕ) := (a + 1).log2 - 1
  have hrepr : ∀ a ∈ s, a + 1 = 2 ^ (f a + 1) := by
    intro a ha
    obtain ⟨ha0, hay, hr⟩ := hs a ha
    obtain ⟨k, hk⟩ := (rough_iff_succ_power_two ha0 (lt_of_le_of_lt hay hy) he
      (fun p hp hpa hp2 => hneg p hp (le_trans hpa hay) hp2)).mp hr
    have hk0 : k ≠ 0 := by
      rintro rfl
      simp at hk
      omega
    have hf : f a = k - 1 := by simp [f, hk, Nat.log2_two_pow]
    rw [hf, Nat.sub_add_cancel (by omega), hk]
  have hinj : Set.InjOn f (↑s : Set ℕ) := by
    intro a ha b hb hab
    have h1 := hrepr a ha
    have h2 := hrepr b hb
    rw [hab, ← h2] at h1
    omega
  calc
    _ = ∑ k ∈ s.image f, 1 / ((2 : ℝ) ^ (k + 1) - 1) := by
      rw [Finset.sum_image hinj]
      apply Finset.sum_congr rfl
      intro a ha
      have hreal : (a : ℝ) + 1 = (2 : ℝ) ^ (f a + 1) := by
        exact_mod_cast hrepr a ha
      have harg : (a : ℝ) = (2 : ℝ) ^ (f a + 1) - 1 := by linarith
      exact (congrArg (fun x : ℝ => 1 / x) harg)
    _ ≤ 2 := power_offsets_finite_sum_le_two (s.image f)

/-- Shifting an even endpoint and an odd offset by one preserves roughness exactly. -/
theorem rough_succ_iff_of_even_odd {n a : ℕ} (han : a < n)
    (he : n % 2 = 0) (ho : a % 2 = 1) :
    Rough (n + 1) (a + 1) ↔ Rough n a := by
  have hsub : (n + 1) - (a + 1) = n - a := by omega
  constructor
  · intro h p hp hpa hd
    exact h p hp (by omega) (hsub.symm ▸ hd)
  · intro h p hp hpa hd
    have hd' : p ∣ n - a := hsub ▸ hd
    rcases le_or_gt p a with hle | hgt
    · exact h p hp hle hd'
    · have hpEq : p = a + 1 := by omega
      rcases hp.eq_two_or_odd with hp2 | hpodd
      · rw [hp2, Nat.dvd_iff_mod_eq_zero] at hd'
        omega
      · omega

/-- The even endpoint has no even positive rough offset. -/
theorem rough_odd_of_even {n a : ℕ} (ha : 0 < a) (han : a < n) (he : n % 2 = 0)
    (h : Rough n a) : a % 2 = 1 := by
  by_contra hpar
  have ha2 : 2 ≤ a := by omega
  have hd : 2 ∣ n - a := by rw [Nat.dvd_iff_mod_eq_zero]; omega
  exact h 2 Nat.prime_two ha2 hd

/-- At an odd endpoint, offset one is the only odd rough offset. -/
theorem rough_even_of_odd {n a : ℕ} (ha : 1 < a) (han : a < n) (he : n % 2 = 1)
    (h : Rough n a) : a % 2 = 0 := by
  by_contra hpar
  have hd : 2 ∣ n - a := by rw [Nat.dvd_iff_mod_eq_zero]; omega
  exact h 2 Nat.prime_two (by omega) hd

theorem rough_iff_translated (n a : ℕ) : Rough n a ↔ Erdos460.Rough (n - a) a := by
  constructor
  · intro h
    exact Or.inr (fun p hp hd => lt_of_not_ge (fun hpa => h p hp hpa hd))
  · rintro (h | h) p hp hpa hd
    · rw [h] at hd
      exact hp.not_dvd_one hd
    · exact (not_lt_of_ge hpa) (h p hp hd)

/-- Bound for the repository's actual forced-rough prefix in translated coordinates. -/
theorem forced_prefix_le_two {n y : ℕ} (hy : y < n) (he : n % 2 = 0)
    (hneg : ∀ p : ℕ, p.Prime → p ≤ y → p ≠ 2 → p ∣ n + 1) :
    Erdos460.weight n ((Erdos460.roughSet n).filter (fun m => n - m ≤ y)) ≤ 2 := by
  classical
  let T := (Erdos460.roughSet n).filter (fun m => n - m ≤ y)
  have hT : ∀ m ∈ T, (1 ≤ m ∧ m < n) ∧ n - m ≤ y ∧ Erdos460.Rough m (n - m) := by
    intro m hm
    have hm' := Finset.mem_filter.mp hm
    have hm'' : m ∈ Finset.Ico 1 n ∧ Erdos460.Rough m (n - m) := by
      simpa only [Erdos460.roughSet, Finset.mem_filter] using hm'.1
    exact ⟨Finset.mem_Ico.mp hm''.1, hm'.2, hm''.2⟩
  have hinj : Set.InjOn (fun m : ℕ => n - m) (↑T : Set ℕ) := by
    intro a ha b hb hab
    have h1 := (hT a ha).1.2
    have h2 := (hT b hb).1.2
    change n - a = n - b at hab
    omega
  have hoff : ∀ a ∈ T.image (fun m => n - m), 0 < a ∧ a ≤ y ∧ Rough n a := by
    intro a ha
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨⟨hm1, hmn⟩, hmY, hr⟩ := hT m hm
    refine ⟨by omega, hmY, (rough_iff_translated n (n - m)).mpr ?_⟩
    rwa [show n - (n - m) = m by omega]
  change (∑ m ∈ T, 1 / ((n - m : ℕ) : ℝ)) ≤ 2
  rw [← Finset.sum_image (f := fun a : ℕ => 1 / (a : ℝ)) hinj]
  exact rough_prefix_le_two hy he hneg _ hoff

/-- Growing offsets, first step: under the parity trap at scale `y`, every odd
prime divisor of `a + 1` for a rough offset `a` (of any size) exceeds `y`.
For `a ≤ y` this recovers the power-of-two classification; for larger `a` it
forces `a + 1 = 2^k * m` with `m` odd and all prime factors of `m` above `y`. -/
theorem odd_prime_dvd_succ_gt_of_rough {n y a p : ℕ} (ha : 0 < a) (han : a < n)
    (he : n % 2 = 0)
    (hneg : ∀ q : ℕ, q.Prime → q ≤ y → q ≠ 2 → q ∣ n + 1)
    (hr : Rough n a) (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ a + 1) :
    y < p := by
  by_contra hle
  have hle : p ≤ y := Nat.le_of_not_gt hle
  have haodd : a % 2 = 1 := rough_odd_of_even ha han he hr
  have hpa : p ≤ a := by
    have hle1 : p ≤ a + 1 := Nat.le_of_dvd (by omega) hd
    rcases hp.odd_of_ne_two hp2 with ⟨k, hk⟩
    omega
  have htotal : p ∣ (a + 1) + (n - a) := by
    have hsum : (a + 1) + (n - a) = n + 1 := by omega
    rw [hsum]
    exact hneg p hp hle hp2
  exact hr p hp hpa ((Nat.dvd_add_iff_right hd).mpr htotal)

/-- The parity trap extends from offsets `a ≤ y` to offsets `a < 2 * y`:
a rough offset below `2 * y` still satisfies `a + 1 = 2 ^ k`.  The extra
factor of two is the parity factor: a non-power `a + 1` is divisible both by
`2` and by an odd prime above `y`, hence is at least `2 * (y + 1)`. -/
theorem rough_lt_two_mul_succ_eq_two_pow {n y a : ℕ} (ha : 0 < a) (han : a < n)
    (he : n % 2 = 0)
    (hneg : ∀ q : ℕ, q.Prime → q ≤ y → q ≠ 2 → q ∣ n + 1)
    (hr : Rough n a) (hay : a < 2 * y) :
    ∃ k : ℕ, a + 1 = 2 ^ k := by
  refine (Nat.eq_two_pow_or_exists_odd_prime_and_dvd (a + 1)).resolve_right ?_
  rintro ⟨p, hp, hd, k, hk⟩
  have hp2 : p ≠ 2 := by omega
  have hpy : y < p := odd_prime_dvd_succ_gt_of_rough ha han he hneg hr hp hp2 hd
  have haodd : a % 2 = 1 := rough_odd_of_even ha han he hr
  have h2 : 2 ∣ a + 1 := by rw [Nat.dvd_iff_mod_eq_zero]; omega
  have hcop : Nat.Coprime 2 p := by
    rw [Nat.coprime_primes Nat.prime_two hp]
    omega
  have hle : 2 * p ≤ a + 1 :=
    Nat.le_of_dvd (by omega) (hcop.mul_dvd_of_dvd_of_dvd h2 hd)
  omega

/-- Contrapositive form: the first rough offset that is not of the form
`2 ^ k - 1` lies strictly beyond `2 * y`.  Growing offsets below `2 * y`
cannot rescue divergence at a parity-trap endpoint; any rescue must come
from offsets `a > 2 * y` with `a + 1 = 2 ^ k * m`, `m > 1` odd, all prime
factors of `m` above `y`. -/
theorem nonpower_rough_gt_two_mul {n y a : ℕ} (ha : 0 < a) (han : a < n)
    (he : n % 2 = 0)
    (hneg : ∀ q : ℕ, q.Prime → q ≤ y → q ≠ 2 → q ∣ n + 1)
    (hr : Rough n a) (hnp : ¬ ∃ k : ℕ, a + 1 = 2 ^ k) :
    2 * y < a := by
  have haodd : a % 2 = 1 := rough_odd_of_even ha han he hr
  by_contra hle
  have hle : a ≤ 2 * y := Nat.le_of_not_gt hle
  exact hnp (rough_lt_two_mul_succ_eq_two_pow ha han he hneg hr (by omega))

/-- The weighted prefix bound extends to offsets below `2 * y`: any finite
selection of rough offsets `a < 2 * y` at a parity-trap endpoint has
reciprocal mass at most `2`. -/
theorem rough_prefix_lt_two_mul_le_two {n y : ℕ} (he : n % 2 = 0)
    (hneg : ∀ q : ℕ, q.Prime → q ≤ y → q ≠ 2 → q ∣ n + 1)
    (s : Finset ℕ) (hs : ∀ a ∈ s, 0 < a ∧ a < n ∧ a < 2 * y ∧ Rough n a) :
    (∑ a ∈ s, 1 / (a : ℝ)) ≤ 2 := by
  let f (a : ℕ) := (a + 1).log2 - 1
  have hrepr : ∀ a ∈ s, a + 1 = 2 ^ (f a + 1) := by
    intro a ha
    obtain ⟨ha0, han, hay, hr⟩ := hs a ha
    obtain ⟨k, hk⟩ := rough_lt_two_mul_succ_eq_two_pow ha0 han he hneg hr hay
    have hk0 : k ≠ 0 := by
      rintro rfl
      simp at hk
      omega
    have hf : f a = k - 1 := by simp [f, hk, Nat.log2_two_pow]
    rw [hf, Nat.sub_add_cancel (by omega), hk]
  have hinj : Set.InjOn f (↑s : Set ℕ) := by
    intro a ha b hb hab
    have h1 := hrepr a ha
    have h2 := hrepr b hb
    rw [hab, ← h2] at h1
    omega
  calc
    _ = ∑ k ∈ s.image f, 1 / ((2 : ℝ) ^ (k + 1) - 1) := by
      rw [Finset.sum_image hinj]
      apply Finset.sum_congr rfl
      intro a ha
      have hreal : (a : ℝ) + 1 = (2 : ℝ) ^ (f a + 1) := by
        exact_mod_cast hrepr a ha
      have harg : (a : ℝ) = (2 : ℝ) ^ (f a + 1) - 1 := by linarith
      exact (congrArg (fun x : ℝ => 1 / x) harg)
    _ ≤ 2 := power_offsets_finite_sum_le_two (s.image f)

/-- Bound for the repository's actual forced-rough prefix below `2 * y`,
in translated coordinates. -/
theorem forced_prefix_lt_two_mul_le_two {n y : ℕ} (he : n % 2 = 0)
    (hneg : ∀ q : ℕ, q.Prime → q ≤ y → q ≠ 2 → q ∣ n + 1) :
    Erdos460.weight n ((Erdos460.roughSet n).filter (fun m => n - m < 2 * y)) ≤ 2 := by
  classical
  let T := (Erdos460.roughSet n).filter (fun m => n - m < 2 * y)
  have hT : ∀ m ∈ T, (1 ≤ m ∧ m < n) ∧ n - m < 2 * y ∧ Erdos460.Rough m (n - m) := by
    intro m hm
    have hm' := Finset.mem_filter.mp hm
    have hm'' : m ∈ Finset.Ico 1 n ∧ Erdos460.Rough m (n - m) := by
      simpa only [Erdos460.roughSet, Finset.mem_filter] using hm'.1
    exact ⟨Finset.mem_Ico.mp hm''.1, hm'.2, hm''.2⟩
  have hinj : Set.InjOn (fun m : ℕ => n - m) (↑T : Set ℕ) := by
    intro a ha b hb hab
    have h1 := (hT a ha).1.2
    have h2 := (hT b hb).1.2
    change n - a = n - b at hab
    omega
  have hoff : ∀ a ∈ T.image (fun m => n - m),
      0 < a ∧ a < n ∧ a < 2 * y ∧ Rough n a := by
    intro a ha
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨⟨hm1, hmn⟩, hmY, hr⟩ := hT m hm
    refine ⟨by omega, by omega, hmY, (rough_iff_translated n (n - m)).mpr ?_⟩
    rwa [show n - (n - m) = m by omega]
  change (∑ m ∈ T, 1 / ((n - m : ℕ) : ℝ)) ≤ 2
  rw [← Finset.sum_image (f := fun a : ℕ => 1 / (a : ℝ)) hinj]
  exact rough_prefix_lt_two_mul_le_two he hneg _ hoff

#print axioms rough_iff_translated
#print axioms forced_prefix_le_two
#print axioms rough_succ_iff_of_even_odd
#print axioms rough_odd_of_even
#print axioms rough_even_of_odd
#print axioms power_offsets_finite_sum_le_two
#print axioms rough_iff_succ_power_two
#print axioms rough_prefix_le_two
#print axioms odd_prime_dvd_succ_gt_of_rough
#print axioms rough_lt_two_mul_succ_eq_two_pow
#print axioms nonpower_rough_gt_two_mul
#print axioms rough_prefix_lt_two_mul_le_two
#print axioms forced_prefix_lt_two_mul_le_two

end RoughParityShadow
