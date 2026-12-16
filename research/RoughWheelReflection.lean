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

/-- Inside a positive wheel shift, the short rough pattern is copied from
the smaller endpoint h, plus precisely one extra offset at h+1.
This holds for growing h, not just for each fixed shift. -/
theorem positive_rough_iff {M Y h a : ℕ}
    (hw : ∀ p : ℕ, p.Prime → p ≤ Y → p ∣ M)
    (hM : Y + 1 < M) (hh : 2 ≤ h) (haY : a ≤ Y) :
    Rough (M + h - a) a ↔ (a < h ∧ Rough (h-a) a) ∨ a = h+1 := by
  have hn : M + h - a ≠ 1 := by omega
  by_cases hah : a < h
  · have he : M+h-a = M+(h-a) := by omega
    have ht : Rough (M+h-a) a ↔ Rough (h-a) a := by
      constructor
      · intro hr
        right
        intro p hp hd
        by_contra! hle
        have hpM := hw p hp (hle.trans haY)
        apply (Nat.not_lt_of_ge hle)
        exact hr.resolve_left hn p hp (he ▸ Nat.dvd_add hpM hd)
      · intro hr
        right
        intro p hp hd
        by_contra! hle
        have hpM := hw p hp (hle.trans haY)
        rw [he] at hd
        have hrdiv : p ∣ h-a := by
          simpa only [Nat.add_sub_cancel_left] using Nat.dvd_sub hd hpM
        rcases hr with hu | hr
        · rw [hu] at hrdiv
          exact hp.not_dvd_one hrdiv
        · exact (Nat.not_lt_of_ge hle) (hr p hp hrdiv)
    have hne : a ≠ h+1 := by omega
    simpa only [hah, true_and, hne, or_false] using ht
  · have hleft : ¬ (a < h ∧ Rough (h-a) a) := fun h' => hah h'.1
    simp only [hleft, false_or]
    constructor
    · intro hr
      by_contra hne
      by_cases hae : a = h
      · have hprime : Nat.Prime 2 := Nat.prime_two
        have hd : 2 ∣ M + h - a := by
          have he : M + h - a = M := by omega
          rw [he]
          exact hw 2 hprime (by omega)
        exact (show ¬ a < 2 by omega) (hr.resolve_left hn 2 hprime hd)
      · have hne1 : a-h ≠ 1 := by omega
        have hp := Nat.minFac_prime hne1
        have hd := Nat.minFac_dvd (a-h)
        have hle : (a-h).minFac ≤ a := (Nat.minFac_le (by omega)).trans (by omega)
        have he : M+h-a = M-(a-h) := by omega
        exact (Nat.not_lt_of_ge hle)
          (hr.resolve_left hn _ hp (he ▸ Nat.dvd_sub (hw _ hp (hle.trans haY)) hd))
    · intro hae
      right
      intro p hp hd
      by_contra! hle
      have he : M-(M+h-a) = 1 := by omega
      exact hp.not_dvd_one (he ▸ Nat.dvd_sub (hw p hp (hle.trans haY)) hd)

open Classical in
/-- Exact reciprocal mass identity, using actual shifted offsets. -/
theorem positive_rough_mass_eq {M Y h : ℕ}
    (hw : ∀ p : ℕ, p.Prime → p ≤ Y → p ∣ M)
    (hM : Y + 1 < M) (hh : 2 ≤ h) (hY : h+1 ≤ Y) :
    (∑ a ∈ (Finset.Icc 1 Y).filter (fun a => Rough (M+h-a) a), (1 : ℝ) / a) =
      (∑ a ∈ (Finset.Ico 1 h).filter (fun a => Rough (h-a) a), (1 : ℝ) / a) +
        (1 : ℝ) / ((h+1 : ℕ) : ℝ) := by
  have hset : (Finset.Icc 1 Y).filter (fun a => Rough (M+h-a) a) =
      insert (h+1) ((Finset.Ico 1 h).filter (fun a => Rough (h-a) a)) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨ha, hle⟩, hr⟩
      rcases (positive_rough_iff hw hM hh hle).mp hr with ⟨ht, hr'⟩ | he
      · exact Or.inr ⟨⟨ha, ht⟩, hr'⟩
      · exact Or.inl he
    · rintro (rfl | ⟨⟨ha, ht⟩, hr⟩)
      · exact ⟨⟨by omega, hY⟩, (positive_rough_iff hw hM hh hY).mpr (Or.inr rfl)⟩
      · have hle : a ≤ Y := by omega
        exact ⟨⟨ha, hle⟩, (positive_rough_iff hw hM hh hle).mpr (Or.inl ⟨ht, hr⟩)⟩
  rw [hset, Finset.sum_insert]
  · exact add_comm _ _
  · simp only [Finset.mem_filter, Finset.mem_Ico]
    omega

end Erdos460.RoughWheelReflection

#print axioms Erdos460.RoughWheelReflection.reflected_rough_iff
#print axioms Erdos460.RoughWheelReflection.reflected_rough_iff_prime
#print axioms Erdos460.RoughWheelReflection.reflected_rough_mass_eq

#print axioms Erdos460.RoughWheelReflection.positive_rough_iff
#print axioms Erdos460.RoughWheelReflection.positive_rough_mass_eq
