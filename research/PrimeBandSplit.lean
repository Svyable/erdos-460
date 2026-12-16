import Mathlib.Data.Nat.Prime.Basic

namespace PrimeBandSplit

/-- Prime offsets in the upper two thirds cannot share a translated prime
factor when the endpoint absorbs every prime in the lower third. -/
theorem noCommonPrime {D n p q r : ℕ} (hn : D ≤ n) (hp : p.Prime)
    (hp' : D < 3 * p) (hp2 : p ≠ 2) (hq : q.Prime) (hq2 : q ≠ 2)
    (hpq : p < q) (hqD : q ≤ D) (hr : r.Prime)
    (hsmall : ∀ t : ℕ, t.Prime → 3 * t ≤ D → t ∣ n)
    (hD : 9 ≤ D) (hrp : r ∣ n - p) (hrq : r ∣ n - q) : False := by
  by_cases hrs : 3 * r ≤ D
  · have h := Nat.dvd_sub (hsmall r hr hrs) hrp
    have e : n - (n - p) = p := by omega
    rw [e] at h
    have he : r = p := (Nat.prime_dvd_prime_iff_eq hr hp).mp h
    omega
  · have hd := Nat.dvd_sub hrp hrq
    have e : n - p - (n - q) = q - p := by omega
    rw [e] at hd
    obtain ⟨k, hk⟩ := hd
    have hb : q - p < r * 2 := by omega
    have hk2 : k < 2 := by
      by_contra! hc
      have hm := Nat.mul_le_mul_left r hc
      omega
    have hk0 : k ≠ 0 := by
      intro h
      simp [h] at hk
      omega
    have hk1 : k = 1 := by omega
    simp [hk1] at hk
    have hoP := hp.odd_of_ne_two hp2
    have hoQ := hq.odd_of_ne_two hq2
    have hoR := hr.odd_of_ne_two (by omega)
    obtain ⟨a, ha⟩ := hoP
    obtain ⟨b, hb'⟩ := hoQ
    obtain ⟨c, hc⟩ := hoR
    omega

/-- Any blocker shared with offset one must come from a safe-prime pair. -/
theorem oneBlocker {D n q r : ℕ} (hn : D ≤ n) (hD : 9 ≤ D)
    (hq : q.Prime) (hqD : q ≤ D) (hq' : D < 3 * q) (hr : r.Prime)
    (hsmall : ∀ t : ℕ, t.Prime → 3 * t ≤ D → t ∣ n)
    (hr1 : r ∣ n - 1) (hrq : r ∣ n - q) : q = 2 * r + 1 := by
  have hr' : D < 3 * r := by
    by_contra! h
    have hd := Nat.dvd_sub (hsmall r hr h) hr1
    have e : n - (n - 1) = 1 := by omega
    rw [e] at hd
    exact hr.not_dvd_one hd
  have hd := Nat.dvd_sub hr1 hrq
  have e : n - 1 - (n - q) = q - 1 := by omega
  rw [e] at hd
  obtain ⟨k, hk⟩ := hd
  have hbound : q - 1 < r * 3 := by omega
  have hk3 : k < 3 := by
    by_contra! hc
    have hm := Nat.mul_le_mul_left r hc
    omega
  have hq2 := hq.two_le
  have hqodd := hq.odd_of_ne_two (by omega)
  have hrodd := hr.odd_of_ne_two (by omega)
  obtain ⟨a, ha⟩ := hqodd
  obtain ⟨b, hb⟩ := hrodd
  have casesK : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases casesK with h | h | h <;> simp [h, Nat.mul_comm r 2] at hk <;> omega


/-- A prime in the upper band `(D/3, D]`. -/
def BandPrime (D q : ℕ) : Prop := q.Prime ∧ D < 3 * q ∧ q ≤ D

/-- Offset `a` is rough at endpoint `n`: every prime divisor of the
translate `n - a` exceeds `a`. -/
def RoughOffset (n a : ℕ) : Prop := ∀ r : ℕ, r.Prime → r ∣ n - a → a < r

/-- Every composite `a ≥ 2` has a prime factor `t` with `t * t ≤ a`. -/
theorem exists_small_prime_factor {a : ℕ} (ha : 2 ≤ a) (hna : ¬a.Prime) :
    ∃ t : ℕ, t.Prime ∧ t ∣ a ∧ t * t ≤ a := by
  refine ⟨a.minFac, Nat.minFac_prime (by omega), Nat.minFac_dvd a, ?_⟩
  have h := Nat.minFac_sq_le_self (by omega : 0 < a) hna
  rwa [pow_two] at h

/-- A non-band offset `2 ≤ a ≤ D` shares a small prime factor with any
endpoint absorbing all small primes: it is rejected by both the rough
test and the anchored greedy test. -/
theorem small_blocker {D n a : ℕ} (hD : 9 ≤ D) (ha : 2 ≤ a) (haD : a ≤ D)
    (hband : ¬BandPrime D a)
    (hsmall : ∀ t : ℕ, t.Prime → 3 * t ≤ D → t ∣ n) :
    ∃ t : ℕ, t.Prime ∧ t ∣ n ∧ t ∣ n - a ∧ t ≤ a := by
  by_cases hpa : a.Prime
  · have h3 : 3 * a ≤ D := by
      by_contra h
      exact hband ⟨hpa, by omega, haD⟩
    exact ⟨a, hpa, hsmall a hpa h3,
      Nat.dvd_sub (hsmall a hpa h3) (dvd_refl a), le_refl a⟩
  · obtain ⟨t, ht, hta, htsq⟩ := exists_small_prime_factor ha hpa
    have h3 : 3 * t ≤ D := by
      by_contra h
      have hlt : D < 3 * t := Nat.lt_of_not_ge h
      have ht2 := ht.two_le
      rcases eq_or_lt_of_le ht2 with rfl | ht3
      · omega
      · have hmul : 3 * t ≤ t * t := Nat.mul_le_mul_right t ht3
        omega
    have htn := hsmall t ht h3
    exact ⟨t, ht, htn, Nat.dvd_sub htn hta,
      Nat.le_of_dvd (by omega) hta⟩

/-- **Rough classification (CRT assembly, rough side).** Given an endpoint
absorbing all small primes, no band prime dividing `n`, and a prescribed
predecessor arrow `p ∣ n - q` from a smaller band prime for every band
prime `q ≠ q₀` (the CRT prescription), the rough offsets in `[1, D]` are
exactly `1` and the least band prime `q₀`.  CRT existence of such an `n`
is NOT proved here; this is the classification conditional on that data. -/
theorem rough_classification {D n q₀ : ℕ} (hn : D ≤ n) (hD : 9 ≤ D)
    (hsmall : ∀ t : ℕ, t.Prime → 3 * t ≤ D → t ∣ n)
    (hq₀ : BandPrime D q₀)
    (hq₀min : ∀ q : ℕ, BandPrime D q → q₀ ≤ q)
    (hres : ∀ q : ℕ, BandPrime D q → ¬q ∣ n)
    (harrow : ∀ q : ℕ, BandPrime D q → q ≠ q₀ →
      ∃ p : ℕ, BandPrime D p ∧ p < q ∧ p ∣ n - q) :
    ∀ a : ℕ, 1 ≤ a → a ≤ D → (RoughOffset n a ↔ a = 1 ∨ a = q₀) := by
  intro a ha1 haD
  constructor
  · intro hrough
    by_cases ha : a = 1
    · exact Or.inl ha
    by_cases hband : BandPrime D a
    · by_cases haq : a = q₀
      · exact Or.inr haq
      · obtain ⟨p, hp, hpa, hpdvd⟩ := harrow a hband haq
        have := hrough p hp.1 hpdvd
        omega
    · obtain ⟨t, ht, -, htdvd, hta⟩ :=
        small_blocker hD (by omega) haD hband hsmall
      have := hrough t ht htdvd
      omega
  · rintro (rfl | rfl)
    · intro r hr _
      exact hr.one_lt
    · intro r hr hrdvd
      by_contra hle
      have hle : r ≤ a := Nat.le_of_not_gt hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · have hdvd : a ∣ n - a := heq ▸ hrdvd
        have hadd := Nat.dvd_add hdvd (dvd_refl a)
        rw [Nat.sub_add_cancel (by omega : a ≤ n)] at hadd
        exact hres a hq₀ hadd
      · by_cases h3 : 3 * r ≤ D
        · have h := Nat.dvd_sub (hsmall r hr h3) hrdvd
          have e : n - (n - a) = a := by omega
          rw [e] at h
          have : r = a := (Nat.prime_dvd_prime_iff_eq hr hq₀.1).mp h
          omega
        · have hrband : BandPrime D r := ⟨hr, by omega, by omega⟩
          have := hq₀min r hrband
          omega

/-- **Greedy acceptance (CRT assembly, greedy side).** Under the same
small-prime absorption, no band prime dividing `n`, and the safe-prime
exclusion `hsafe` (the Bertrand input: the prescribed successor of any
blocker `r ∣ n - 1` is never `2r + 1`), every band prime translate is
coprime to the anchor `n`, to offset `1`, and to every earlier band
prime translate — so the anchored greedy scan accepts all band primes. -/
theorem greedy_band_coprime {D n q : ℕ} (hn : D ≤ n) (hD : 9 ≤ D)
    (hsmall : ∀ t : ℕ, t.Prime → 3 * t ≤ D → t ∣ n)
    (hq : BandPrime D q) (hqn : ¬q ∣ n)
    (hsafe : ∀ r : ℕ, r.Prime → r ∣ n - 1 → q ≠ 2 * r + 1) :
    Nat.Coprime (n - q) n ∧ Nat.Coprime (n - q) (n - 1) ∧
      ∀ p : ℕ, BandPrime D p → p < q → Nat.Coprime (n - q) (n - p) := by
  obtain ⟨hqprime, hq3, hqD⟩ := hq
  refine ⟨?_, ?_, ?_⟩
  · apply Nat.coprime_of_dvd
    intro r hr hrq hrn
    have h := Nat.dvd_sub hrn hrq
    have e : n - (n - q) = q := by omega
    rw [e] at h
    have : r = q := (Nat.prime_dvd_prime_iff_eq hr hqprime).mp h
    exact hqn (this ▸ hrn)
  · apply Nat.coprime_of_dvd
    intro r hr hrq hr1
    exact hsafe r hr hr1
      (oneBlocker hn hD hqprime hqD hq3 hr hsmall hr1 hrq)
  · intro p hp hpq
    obtain ⟨hpprime, hp3, hpD⟩ := hp
    apply Nat.coprime_of_dvd
    intro r hr hrq hrp
    exact noCommonPrime hn hpprime hp3 (by omega) hqprime (by omega)
      hpq hqD hr hsmall hD hrp hrq

/-- Non-band offsets `2 ≤ a ≤ D` are rejected by the anchored greedy
scan: their translate shares a small prime with the anchor `n`. -/
theorem greedy_reject_nonband {D n a : ℕ} (hD : 9 ≤ D) (ha : 2 ≤ a)
    (haD : a ≤ D) (hband : ¬BandPrime D a)
    (hsmall : ∀ t : ℕ, t.Prime → 3 * t ≤ D → t ∣ n) :
    ¬Nat.Coprime (n - a) n := by
  obtain ⟨t, ht, htn, hta, -⟩ := small_blocker hD ha haD hband hsmall
  exact Nat.not_coprime_of_dvd_of_dvd ht.one_lt hta htn

-- Controls.  Positive: D = 19 CRT endpoint from the PR body.
example : Nat.Coprime (9863130 - 19) 9863130 := by decide
example : Nat.Coprime (9863130 - 19) (9863130 - 1) := by decide
example : (11 : ℕ) ∣ 9863130 - 13 := by decide
-- Boundary: D = 9, band primes are 5 and 7.
example : BandPrime 9 5 ∧ BandPrime 9 7 ∧ ¬BandPrime 9 3 := by
  refine ⟨⟨by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide⟩, ?_⟩
  rintro ⟨-, h, -⟩; omega
-- Falsifier/sharpness: without `hsafe`, offset 1 can block q = 7 via
-- r = 3 = (7 - 1) / 2, so the Bertrand exclusion is load-bearing.
example : (3 : ℕ) ∣ 10 - 1 ∧ (3 : ℕ) ∣ 10 - 7 ∧ 7 = 2 * 3 + 1 := by decide

#print axioms rough_classification
#print axioms greedy_band_coprime
#print axioms greedy_reject_nonband

end PrimeBandSplit
