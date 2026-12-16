module
public import Finite

@[expose] public section

namespace Erdos460.RoughWheelReflection

/-- Reflect an offset across a prime wheel. Within the wheel, only the
prime factors of the reflected integer decide whether it survives. -/
theorem reflected_rough_iff {M Y h a : ℕ}
    (hw : ∀ p : ℕ, p.Prime → p ≤ Y → p ∣ M)
    (hM : Y + 1 < M) (hha : h < a) (haY : a ≤ Y) :
    Rough (M - a) (a - h) ↔ Rough a (a - h) := by
  have hne : M - a ≠ 1 := by omega
  constructor
  · intro hr
    rcases hr with hr | hr
    · exact (hne hr).elim
    · right
      intro p hp hpa
      by_contra! hle
      exact (Nat.not_lt_of_ge hle) (hr p hp
        (Nat.dvd_sub (hw p hp (by omega)) hpa))
  · intro hr
    right
    intro p hp hpm
    by_contra! hpd
    have hd := Nat.dvd_sub (hw p hp (by omega)) hpm
    have he : M - (M - a) = a := by omega
    rw [he] at hd
    rcases hr with ha | hr
    · rw [ha] at hd
      exact hp.not_dvd_one hd
    · exact (Nat.not_lt_of_ge hpd) (hr p hp hd)

/-- Past twice the shift size, the reflected rough shell is exactly the primes. -/
theorem reflected_rough_iff_prime {M Y h a : ℕ}
    (hw : ∀ p : ℕ, p.Prime → p ≤ Y → p ∣ M)
    (hM : Y + 1 < M) (hh : 0 < h) (ha : 2 * h < a) (haY : a ≤ Y) :
    Rough ((M - h) - (a - h)) (a - h) ↔ a.Prime := by
  rw [show M - h - (a - h) = M - a by omega,
    reflected_rough_iff hw hM (by omega) haY]
  constructor
  · intro hr
    by_contra hn
    rcases hr with ha1 | hr
    · omega
    · have hmin := Nat.minFac_prime (show a ≠ 1 by omega)
      have hp := Nat.minFac_dvd a
      have hrp := hr a.minFac hmin hp
      have hsq := Nat.minFac_sq_le_self (show 0 < a by omega) hn
      have htwo := hmin.two_le
      have hmul := Nat.mul_le_mul_right a.minFac htwo
      rw [pow_two] at hsq
      omega
  · intro hp
    right
    intro p hpp hpa
    have he := (Nat.prime_dvd_prime_iff_eq hpp hp).mp hpa
    omega

open Classical in
/-- A complete shell in the reflected coordinates, with its actual reciprocal
weights. Unlike a sieve asymptotic, this is an exact finite identity. -/
theorem reflected_rough_mass_eq {M Y h : ℕ}
    (hw : ∀ p : ℕ, p.Prime → p ≤ Y → p ∣ M)
    (hM : Y + 1 < M) (hh : 0 < h) :
    (∑ a ∈ (Finset.Ioc (2*h) Y).filter
      (fun a => Rough ((M-h)-(a-h)) (a-h)), (1 : ℝ) / ((a-h : ℕ) : ℝ)) =
      ∑ a ∈ (Finset.Ioc (2*h) Y).filter Nat.Prime, (1 : ℝ) / ((a-h : ℕ) : ℝ) := by
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_Ioc]
  constructor <;> rintro ⟨⟨ha, hY⟩, hr⟩ <;> refine ⟨⟨ha, hY⟩, ?_⟩
  · exact (reflected_rough_iff_prime hw hM hh ha hY).mp hr
  · exact (reflected_rough_iff_prime hw hM hh ha hY).mpr hr

end Erdos460.RoughWheelReflection

#print axioms Erdos460.RoughWheelReflection.reflected_rough_iff
#print axioms Erdos460.RoughWheelReflection.reflected_rough_iff_prime
#print axioms Erdos460.RoughWheelReflection.reflected_rough_mass_eq
