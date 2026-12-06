module
public import Mathlib

@[expose] public section

/-! # Erdős 460 review: cheap lemmas behind the elementary 42N mean bound

ProofBot review artifact (branch `review/lamport-audit-pr3`). These are
building blocks of `research/ElementaryProper.md` §1, not the 42N theorem.
Nothing here is claimed beyond what compiles. -/

open scoped BigOperators
open Finset

namespace Erdos460.MeanLemmas

/-- (F1) Least-prime-factor injectivity on a pairwise coprime set: the step
"for fixed n, each p occurs at most once". -/
theorem minFac_injOn {A : Finset ℕ} (hA : (A : Set ℕ).Pairwise Nat.Coprime)
    {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) (ha1 : a ≠ 1) (hmin : a.minFac = b.minFac) :
    a = b := by
  by_contra hne
  have hcop : Nat.Coprime a b := hA ha hb hne
  have hpa : a.minFac ∣ a := Nat.minFac_dvd a
  have hpb : a.minFac ∣ b := hmin ▸ Nat.minFac_dvd b
  have h1 : a.minFac ∣ 1 := by
    have := Nat.dvd_gcd hpa hpb
    rwa [hcop.gcd_eq_one] at this
  exact (Nat.minFac_prime ha1).one_lt.ne' (Nat.dvd_one.mp h1)

/-- (F2) One dyadic block of the harmonic series has sum at most 1. -/
theorem dyadic_block_le_one (a : ℕ) :
    ∑ d ∈ Ico a (2 * a), (1 : ℝ) / d ≤ 1 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  calc ∑ d ∈ Ico a (2 * a), (1 : ℝ) / d ≤ ∑ _d ∈ Ico a (2 * a), (1 : ℝ) / a := by
        apply sum_le_sum
        intro d hd
        have hd' := (mem_Ico.mp hd).1
        have : (a : ℝ) ≤ d := by exact_mod_cast hd'
        exact one_div_le_one_div_of_le (by exact_mod_cast ha) this
    _ = 1 := by
        rw [sum_const, Nat.card_Ico]
        have : 2 * a - a = a := by omega
        rw [this, nsmul_eq_mul]
        field_simp

/-- (F3) The near range [p, 2^r p) has harmonic sum at most r
(r dyadic blocks); with r = 2k this is the "≤ 2k" near estimate. -/
theorem near_range_le (p r : ℕ) :
    ∑ d ∈ Ico p (2 ^ r * p), (1 : ℝ) / d ≤ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hle : p ≤ 2 ^ r * p := Nat.le_mul_of_pos_left p (by positivity)
    have hle2 : 2 ^ r * p ≤ 2 ^ (r+1) * p := by
      apply Nat.mul_le_mul_right; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [← sum_Ico_consecutive _ hle hle2]
    have hblk := dyadic_block_le_one (2 ^ r * p)
    have he : 2 * (2 ^ r * p) = 2 ^ (r+1) * p := by ring
    rw [he] at hblk
    push_cast
    linarith

/-- (F4) Euler's finite product inequality H_y ≤ Q/φ(Q), Q = y#, stated as
φ(Q)/Q · H_y ≤ 1. Uses Mathlib's Euler product over smooth numbers for the
completely multiplicative m ↦ 1/m (only finitely many primes involved). -/
theorem totient_div_mul_harmonic_le_one (y : ℕ) :
    ((primorial y).totient : ℝ) / (primorial y) * (harmonic y : ℝ) ≤ 1 := by
  classical
  -- the completely multiplicative function m ↦ m⁻¹
  let f : ℕ →* ℝ :=
    { toFun := fun m => (m : ℝ)⁻¹
      map_one' := by simp
      map_mul' := by intro a b; push_cast; rw [mul_inv] }
  have hf : ∀ {p : ℕ}, p.Prime → ‖f p‖ < 1 := by
    intro p hp
    have h1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    simp only [f, MonoidHom.coe_mk, OneHom.coe_mk, norm_inv, Real.norm_natCast]
    exact inv_lt_one_of_one_lt₀ h1
  obtain ⟨-, hsum⟩ :=
    EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric hf (y + 1)
  -- H_y is a finite partial sum over (y+1)-smooth numbers
  have hHle : (harmonic y : ℝ) ≤ ∏ p ∈ (y+1).primesBelow, (1 - f p)⁻¹ := by
    have hsub : ∀ m ∈ Icc 1 y, m ∈ Nat.smoothNumbers (y+1) := by
      intro m hm
      have hm' := mem_Icc.mp hm
      rw [Nat.mem_smoothNumbers']
      intro p hp hpm
      have := Nat.le_of_dvd (by omega) hpm
      omega
    let s : Finset (Nat.smoothNumbers (y+1)) :=
      (Icc 1 y).attach.map ⟨fun m => ⟨m.1, hsub m.1 m.2⟩, by
        intro a b h
        apply Subtype.ext
        have := congrArg Subtype.val h
        exact this⟩
    have hs := sum_le_hasSum s (fun i _ => by
      simp only [f, MonoidHom.coe_mk, OneHom.coe_mk]; positivity) hsum
    have hval : ∑ i ∈ s, f i = harmonic y := by
      simp only [s, sum_map]
      change ∑ x ∈ (Icc 1 y).attach, f x.1 = _
      rw [sum_attach (Icc 1 y) (fun m => f m)]
      simp [f, harmonic_eq_sum_Icc]
    rw [← hval]; exact hs
  -- the product equals Q/φ(Q)
  have hprod : ((primorial y).totient : ℝ) / (primorial y) *
      ∏ p ∈ (y+1).primesBelow, (1 - f p)⁻¹ = 1 := by
    have htot := Nat.totient_eq_mul_prod_factors (primorial y)
    rw [primeFactors_primorial] at htot
    have hQ : (primorial y : ℝ) ≠ 0 := by exact_mod_cast (primorial_pos y).ne'
    have htotR : ((primorial y).totient : ℝ) =
        primorial y * ∏ p ∈ Nat.primesLE y, (1 - (p : ℝ)⁻¹) := by
      have := congrArg (fun q : ℚ => (q : ℝ)) htot
      push_cast at this
      exact this
    have hcancel : (primorial y : ℝ) * (∏ p ∈ Nat.primesLE y, (1 - (p : ℝ)⁻¹)) /
        (primorial y : ℝ) = ∏ p ∈ Nat.primesLE y, (1 - (p : ℝ)⁻¹) := by field_simp
    rw [htotR, hcancel]
    have hne : ∀ p ∈ Nat.primesLE y, (1 - (p : ℝ)⁻¹) ≠ 0 := by
      intro p hp
      have hp' : p.Prime := (Finset.mem_filter.mp hp).2
      have h1 : (1 : ℝ) < p := by exact_mod_cast hp'.one_lt
      have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
      linarith
    rw [show (y+1).primesBelow = Nat.primesLE y from rfl, ← prod_mul_distrib]
    apply prod_eq_one
    intro p hp
    simp only [f, MonoidHom.coe_mk, OneHom.coe_mk]
    exact mul_inv_cancel₀ (hne p hp)
  have hpos : (0 : ℝ) ≤ ((primorial y).totient : ℝ) / (primorial y) := by positivity
  calc ((primorial y).totient : ℝ) / (primorial y) * (harmonic y : ℝ)
      ≤ ((primorial y).totient : ℝ) / (primorial y) *
          ∏ p ∈ (y+1).primesBelow, (1 - f p)⁻¹ := mul_le_mul_of_nonneg_left hHle hpos
    _ = 1 := hprod

/-- (F5) Complete-period count: integers in [1,N] with no prime factor ≤ y
number at most 2N/H_y once y# ≤ N.  This is the "periodic sieve" step of
ElementaryProper.md §1 (before specialising y = 2^ℓ). -/
theorem rough_count_le (N y : ℕ) [DecidablePred fun m : ℕ => ∀ p, p.Prime → p ≤ y → ¬ p ∣ m] (hQN : primorial y ≤ N) :
    (#{m ∈ Icc 1 N | ∀ p, p.Prime → p ≤ y → ¬ p ∣ m} : ℝ) * (harmonic y : ℝ) ≤ 2 * N := by
  classical
  set Q := primorial y with hQdef
  have hQpos : 0 < Q := primorial_pos y
  have hsub : {m ∈ Icc 1 N | ∀ p, p.Prime → p ≤ y → ¬ p ∣ m} ⊆
      {x ∈ Ico 1 (1 + N) | Q.Coprime x} := by
    intro m hm
    rw [mem_filter] at hm ⊢
    refine ⟨by have := mem_Icc.mp hm.1; exact mem_Ico.mpr ⟨this.1, by omega⟩, ?_⟩
    rw [Nat.coprime_comm, Nat.Coprime, ← Nat.coprime_iff_gcd_eq_one]
    apply Nat.coprime_of_dvd
    intro p hp hpm hpQ
    have hpy : p ≤ y := by
      have : p ∈ Q.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpQ, hQpos.ne'⟩
      rw [hQdef, primeFactors_primorial] at this
      exact Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp this).1)
    exact hm.2 p hp hpy hpm
  have hcard := (card_le_card hsub).trans (Nat.Ico_filter_coprime_le 1 N hQpos.ne')
  have hcardR : (#{m ∈ Icc 1 N | ∀ p, p.Prime → p ≤ y → ¬ p ∣ m} : ℝ) ≤
      (Q.totient : ℝ) * ((N / Q : ℕ) + 1) := by exact_mod_cast hcard
  have hdivR : (((N / Q : ℕ) : ℝ) + 1) ≤ 2 * N / Q := by
    have hQR : (0 : ℝ) < Q := by exact_mod_cast hQpos
    have h1 : ((N / Q : ℕ) : ℝ) ≤ (N : ℝ) / Q := Nat.cast_div_le
    have h2 : (1 : ℝ) ≤ (N : ℝ) / Q := by
      rw [le_div_iff₀ hQR]; simpa using (by exact_mod_cast hQN : (Q : ℝ) ≤ N)
    have : 2 * (N : ℝ) / Q = N / Q + N / Q := by ring
    linarith
  have hH : (0 : ℝ) ≤ harmonic y := by
    rw [harmonic_eq_sum_Icc]; push_cast; positivity
  have hE := totient_div_mul_harmonic_le_one y
  rw [← hQdef] at hE
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQpos
  calc (#{m ∈ Icc 1 N | ∀ p, p.Prime → p ≤ y → ¬ p ∣ m} : ℝ) * (harmonic y : ℝ)
      ≤ (Q.totient : ℝ) * (2 * N / Q) * harmonic y := by
        apply mul_le_mul_of_nonneg_right _ hH
        exact hcardR.trans (mul_le_mul_of_nonneg_left hdivR (by positivity))
    _ = 2 * N * ((Q.totient : ℝ) / Q * harmonic y) := by ring
    _ ≤ 2 * N * 1 := by apply mul_le_mul_of_nonneg_left hE; positivity
    _ = 2 * N := by ring

/-- (F6) Harmonic lower bound at powers of two: ℓ/2 ≤ H_{2^ℓ}
(via Mathlib's log(n+1) ≤ H_n and log 2 > 1/2). -/
theorem half_le_harmonic_two_pow (l : ℕ) : (l : ℝ) / 2 ≤ harmonic (2 ^ l) := by
  have h := log_add_one_le_harmonic (2 ^ l)
  have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hmono : Real.log ((2 : ℝ) ^ l) ≤ Real.log (((2 ^ l + 1 : ℕ)) : ℝ) := by
    apply Real.log_le_log (by positivity)
    push_cast; linarith
  rw [Real.log_pow] at hmono
  have : (l : ℝ) / 2 ≤ l * Real.log 2 := by
    have hl : (0 : ℝ) ≤ l := by positivity
    nlinarith
  linarith

/-- (F7) The primorial cutoff bound used in §1: y# ≤ 2^(2^K) when
y = 2^ℓ and ℓ ≤ B = ⌊K/2⌋ (via Mathlib's y# ≤ 4^y). -/
theorem primorial_two_pow_le (l K : ℕ) (hK : 1 ≤ K) (hl : l ≤ K / 2) :
    primorial (2 ^ l) ≤ 2 ^ (2 ^ K) := by
  calc primorial (2 ^ l) ≤ 4 ^ (2 ^ l) := (primorial_lt_four_pow _ (by positivity)).le
    _ = 2 ^ (2 ^ (l + 1)) := by rw [show (4:ℕ) = 2 ^ 2 by norm_num, ← pow_mul]; ring_nf
    _ ≤ 2 ^ (2 ^ K) := by
        apply Nat.pow_le_pow_right (by norm_num)
        apply Nat.pow_le_pow_right (by norm_num)
        omega

/-- (F8) The final constant: for K ≥ 2 and B = ⌊K/2⌋,
∑_{j=1}^K 1/min(2^j-1, B) ≤ 5, so the tail sum is ≤ 4N·5 = 20N. -/
theorem level_constant_le (K : ℕ) (hK : 2 ≤ K) :
    ∑ j ∈ Icc 1 K, (1 : ℝ) / (min (2 ^ j - 1) (K / 2) : ℕ) ≤ 5 := by
  have hB : 1 ≤ K / 2 := by omega
  have hBK : (K : ℝ) ≤ 3 * ((K / 2 : ℕ) : ℝ) := by
    have : K ≤ 3 * (K / 2) := by omega
    exact_mod_cast this
  have hBpos : (0 : ℝ) < ((K / 2 : ℕ) : ℝ) := by exact_mod_cast hB
  -- termwise 1/min(a,b) ≤ 2^(1-j) + 1/B
  have hterm : ∀ j ∈ Icc 1 K, (1 : ℝ) / (min (2 ^ j - 1) (K / 2) : ℕ) ≤
      2 * (1 / 2 : ℝ) ^ j + 1 / ((K / 2 : ℕ) : ℝ) := by
    intro j hj
    have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
    have h2j : 2 ≤ 2 ^ j := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj1
    rcases le_total (2 ^ j - 1) (K / 2) with h | h
    · rw [min_eq_left h]
      have hpos : (0:ℝ) < ((2 ^ j - 1 : ℕ) : ℝ) := by
        have : 0 < 2 ^ j - 1 := by omega
        exact_mod_cast this
      have hge : (2 : ℝ) ^ j / 2 ≤ ((2 ^ j - 1 : ℕ) : ℝ) := by
        have : 2 ^ j ≤ 2 * (2 ^ j - 1) := by omega
        have h' : ((2 ^ j : ℕ) : ℝ) ≤ 2 * ((2 ^ j - 1 : ℕ) : ℝ) := by exact_mod_cast this
        push_cast at h'; linarith
      have : (1 : ℝ) / ((2 ^ j - 1 : ℕ) : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ j := by
        rw [div_le_iff₀ hpos]
        have : (2 : ℝ) * (1 / 2) ^ j * (2 ^ j / 2) = 1 := by
          rw [div_pow, one_pow]; field_simp
        calc (1 : ℝ) = 2 * (1 / 2) ^ j * (2 ^ j / 2) := this.symm
          _ ≤ 2 * (1 / 2) ^ j * ((2 ^ j - 1 : ℕ) : ℝ) := by gcongr
      have : (0 : ℝ) ≤ 1 / ((K / 2 : ℕ) : ℝ) := by positivity
      linarith
    · rw [min_eq_right h]
      have : (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ j := by positivity
      linarith
  calc ∑ j ∈ Icc 1 K, (1 : ℝ) / (min (2 ^ j - 1) (K / 2) : ℕ)
      ≤ ∑ j ∈ Icc 1 K, (2 * (1 / 2 : ℝ) ^ j + 1 / ((K / 2 : ℕ) : ℝ)) := sum_le_sum hterm
    _ = 2 * ∑ j ∈ Icc 1 K, (1 / 2 : ℝ) ^ j + K * (1 / ((K / 2 : ℕ) : ℝ)) := by
        rw [sum_add_distrib, ← mul_sum, sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
    _ ≤ 2 * 1 + 3 := by
        gcongr
        · -- geometric partial sum ≤ 1
          have hgeo : ∀ K : ℕ, ∑ j ∈ Icc 1 K, (1 / 2 : ℝ) ^ j = 1 - (1 / 2) ^ K := by
            intro K
            induction K with
            | zero => simp
            | succ k ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; ring
          rw [hgeo K]
          have : (0 : ℝ) ≤ (1 / 2) ^ K := by positivity
          linarith
        · rw [mul_one_div, div_le_iff₀ hBpos]; linarith
    _ = 5 := by norm_num

end Erdos460.MeanLemmas
