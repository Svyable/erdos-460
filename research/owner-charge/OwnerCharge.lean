import OwnerWheel
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Tactic.IntervalCases

set_option warningAsError true

namespace Erdos460.HalfRough

open scoped BigOperators

/-- Pointwise supply, same `n` and either anchor convention: a
quarter-rough candidate with no eligible odd-gap predecessor and no
reserve obstruction is forced. This is the exact complement of
`quarter_omitted_iff`, stated in the direction a supply argument uses. -/
theorem quarter_forced_of_no_eligible_predecessor {anchor : Bool} {n a : ℕ}
    {B : ℕ → Prop} (hG : Greedy anchor n B) (ha : 8 ≤ a) (han : a < n)
    (hc : Quarter n a)
    (hpred : ∀ p, p.Prime → p ∣ n - a → 2 * p ≤ a →
      ¬ Active anchor B (a - 2 * p))
    (hres : ¬ ReserveBlocker anchor n a) :
    B a := by
  by_contra hno
  rcases (quarter_omitted_iff hG ha han hc).mp hno with
    ⟨p, hp, hd, h2p, hact⟩ | hreserve
  · exact hpred p hp hd h2p hact
  · exact hres hreserve

/-- The witness prime of an owner target lies in the quarter band:
`b + 2p < 4p`, equivalently `b < 2p`. -/
theorem owner_target_lt {n b p : ℕ} (h : OwnerTarget n b p) :
    b + 2 * p < 4 * p := by
  obtain ⟨hp, -, han, hpd, hrough⟩ := h
  have hd : p ∣ n - (b + 2 * p) := by
    have hsub := Nat.dvd_sub hpd (dvd_mul_left p 2)
    rwa [show n - b = (n - (b + 2 * p)) + 2 * p by omega,
      Nat.add_sub_cancel] at hsub
  exact hrough p hp hd

/-- Distinct witness primes billed to one owner are distinct prime
divisors of `n - b`, so their product divides `n - b`. No primorial,
parity, or anchor hypothesis is used. -/
theorem owner_witness_prod_dvd {n b : ℕ} (P : Finset ℕ)
    (hP : ∀ p ∈ P, OwnerTarget n b p) :
    ∏ p ∈ P, p ∣ n - b :=
  Finset.prod_primes_dvd (n - b)
    (fun p hpP => (hP p hpP).1.prime)
    (fun p hpP => (hP p hpP).2.2.2.1)

theorem owner_witness_prod_le {n b : ℕ} (P : Finset ℕ) (hb : b < n)
    (hP : ∀ p ∈ P, OwnerTarget n b p) :
    ∏ p ∈ P, p ≤ n - b :=
  Nat.le_of_dvd (Nat.sub_pos_of_lt hb) (owner_witness_prod_dvd P hP)

/-- Aggregate reciprocal charge of one owner's fibre in a window
`[L, U]`: at most one `1 / L` per distinct witness prime. -/
theorem owner_charge_le_card_div {n b L : ℕ} (P : Finset ℕ) (hL : 0 < L)
    (hP : ∀ p ∈ P, OwnerTarget n b p ∧ L ≤ b + 2 * p) :
    (∑ p ∈ P, (1 : ℚ) / (b + 2 * p)) ≤ P.card / L := by
  calc
    _ ≤ ∑ _p ∈ P, (1 : ℚ) / L := by
      apply Finset.sum_le_sum
      intro p hpP
      apply one_div_le_one_div_of_le
      · exact_mod_cast hL
      · exact_mod_cast (hP p hpP).2
    _ = (P.card : ℚ) / L := by simp [nsmul_eq_mul, div_eq_mul_inv]

/-- The product constraint in exponential form: if every row of the
fibre lies at or above `L`, then `L ^ card ≤ 4 ^ card * (n - b)`.
Together with the spacing cap this is the whole aggregate input
available from distinct witnesses alone. -/
theorem owner_pow_card_le {n b L : ℕ} (P : Finset ℕ) (hb : b < n)
    (hP : ∀ p ∈ P, OwnerTarget n b p ∧ L ≤ b + 2 * p) :
    L ^ P.card ≤ 4 ^ P.card * (n - b) := by
  calc
    L ^ P.card = ∏ _p ∈ P, L := (Finset.prod_const L).symm
    _ ≤ ∏ p ∈ P, 4 * p := by
      apply Finset.prod_le_prod (fun p _ => Nat.zero_le L)
      intro p hpP
      exact le_of_lt (lt_of_le_of_lt (hP p hpP).2
        (owner_target_lt (hP p hpP).1))
    _ = 4 ^ P.card * ∏ p ∈ P, p := by
      rw [Finset.prod_mul_distrib, Finset.prod_const]
    _ ≤ 4 ^ P.card * (n - b) :=
      Nat.mul_le_mul_left _
        (owner_witness_prod_le P hb (fun p hpP => (hP p hpP).1))

/-- Twelve-slot aggregate charge: when `3 ∣ n` and `3 ∤ b`, the
spacing cap from `owner_interval_capacity` bounds the whole fibre
charge in `[L, U]` by `((U - L) / 12 + 1) / L`. -/
theorem owner_interval_charge_le_twelve {n b L U : ℕ} (P : Finset ℕ)
    (hn : 3 ∣ n) (hb : ¬ 3 ∣ b) (hL : 0 < L)
    (hP : ∀ p ∈ P, OwnerTarget n b p ∧ L ≤ b + 2 * p ∧
      b + 2 * p ≤ U ∧ 12 ≤ b + 2 * p) :
    (∑ p ∈ P, (1 : ℚ) / (b + 2 * p)) ≤ ((U - L) / 12 + 1 : ℕ) / L := by
  have hcard : P.card ≤ (U - L) / 12 + 1 := by
    have hcap := owner_interval_capacity (P.image (fun p => b + 2 * p)) hn hb
      (by
        intro a ha
        obtain ⟨p, hpP, rfl⟩ := Finset.mem_image.mp ha
        exact ⟨(hP p hpP).2.1, (hP p hpP).2.2.1, (hP p hpP).2.2.2,
          p, (hP p hpP).1, rfl⟩)
    have hinj : (P.image (fun p => b + 2 * p)).card = P.card := by
      apply Finset.card_image_of_injOn
      intro p _ q _ h
      omega
    omega
  refine le_trans (owner_charge_le_card_div P hL
    (fun p hpP => ⟨(hP p hpP).1, (hP p hpP).2.1⟩)) ?_
  apply div_le_div_of_nonneg_right
  · exact_mod_cast hcard
  · exact_mod_cast Nat.zero_le L

/-- Falsifier for the constant-one per-owner charge, in both anchor
conventions at the same `n`, for an explicit unbounded family.
Owner `9` is selected and rejects the four quarter-rough rows
`19, 31, 43, 55` via witness primes `5, 11, 17, 23`, yet
`1/19 + 1/31 + 1/43 + 1/55 > 1/9`. Hence no aggregate argument can
charge each owner's rejected quarter-rough weight to `1 / b` with
constant one below the cubic cutoff; a constant `≥ 1583748/1392985`,
cross-owner accounting, or a pointwise supply is necessary. -/
theorem owner_charge_one_fails_unbounded (s : ℕ) (anchor : Bool)
    {B : ℕ → Prop} (hG : Greedy anchor (107534 + 645795150 * s) B) :
    B 9 ∧ ¬ B 19 ∧ ¬ B 31 ∧ ¬ B 43 ∧ ¬ B 55 ∧
      Quarter (107534 + 645795150 * s) 19 ∧
      Quarter (107534 + 645795150 * s) 31 ∧
      Quarter (107534 + 645795150 * s) 43 ∧
      Quarter (107534 + 645795150 * s) 55 ∧
      (1 : ℚ) / 9 < 1 / 19 + 1 / 31 + 1 / 43 + 1 / 55 := by
  set n := 107534 + 645795150 * s with hn_def
  have hn_eq : n = 9 + 21505 * (5 + 30030 * s) := by ring
  have hn9 : n - 9 = 21505 * (5 + 30030 * s) := by omega
  have hneven : 2 ∣ n := by omega
  -- Offset 4 is rejected in both conventions: it shares the prime 2
  -- with the anchor 0 (anchored) or with the reserve 2 (unanchored).
  have hB2 : anchor = false → B 2 := by
    intro hanchor
    refine (hG 2).mpr ⟨by norm_num, by omega, ?_⟩
    intro b hb hact
    interval_cases b
    · rcases hact with hB0 | ⟨hf, -⟩
      · exact absurd ((hG 0).mp hB0).1 (by norm_num)
      · rw [hanchor] at hf; cases hf
    · have he : n - 1 = (n - 2) + 1 := by omega
      rw [he]
      exact Nat.coprime_succ_self_right (n - 2)
  have hnotB4 : ¬ B 4 := by
    intro hB4
    have hcop : ∀ b < 4, Active anchor B b → Nat.Coprime (n - 4) (n - b) :=
      ((hG 4).mp hB4).2.2
    cases anchor with
    | true =>
      exact (Nat.Prime.not_coprime_iff_dvd.mpr
        ⟨2, Nat.prime_two, by omega, by simpa using hneven⟩)
        (hcop 0 (by norm_num) (Or.inr ⟨rfl, rfl⟩))
    | false =>
      exact (Nat.Prime.not_coprime_iff_dvd.mpr
        ⟨2, Nat.prime_two, by omega, by omega⟩)
        (hcop 2 (by norm_num) (Or.inl (hB2 rfl)))
  -- Owner 9 is selected in both conventions. A common prime divisor
  -- of `n - 9` and `n - b` for `b < 9` divides `9 - b`, so it is
  -- 2, 3, 5, or 7; the first, second, and fourth do not divide
  -- `n - 9 = 21505 * (5 + 30030 * s)`, and 5 forces `b = 4`.
  have hB9 : B 9 := by
    refine (hG 9).mpr ⟨by norm_num, by omega, ?_⟩
    intro b hb hact
    by_contra hnc
    obtain ⟨p, hp, hp9, hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    have hpdvd : p ∣ 9 - b := by
      have he : (n - b) - (n - 9) = 9 - b := by omega
      rw [← he]
      exact Nat.dvd_sub hpb hp9
    have hple : p ≤ 9 := le_trans (Nat.le_of_dvd (by omega) hpdvd) (by omega)
    have hpge : 2 ≤ p := hp.two_le
    interval_cases p <;> norm_num at hp
    · omega
    · omega
    · have hb4 : b = 4 := by omega
      subst hb4
      rcases hact with hB4 | ⟨-, h0⟩
      · exact hnotB4 hB4
      · omega
    · omega
  -- Each row is quarter-rough: a prime divisor `q ≤ a / 4` would be
  -- among 2, 3, 5, 7, 11, 13, and none divides the corresponding
  -- `n - a`, uniformly in `s` since `645795150` is a multiple of
  -- each of them.
  have hquarter : ∀ a ∈ [19, 31, 43, 55], Quarter n a := by
    intro a ha q hq hd
    by_contra hle
    push Not at hle
    have hqle : q ≤ 13 := by
      fin_cases ha <;> omega
    have hqge : 2 ≤ q := hq.two_le
    obtain ⟨k, hk⟩ := hd
    interval_cases q <;> norm_num at hq <;>
      fin_cases ha <;> omega
  -- Each row is rejected by owner 9 via its witness prime.
  have hreject : ∀ a p : ℕ, p.Prime → p ∣ 21505 → a = 9 + 2 * p →
      ¬ B a := by
    intro a p hp hp21505 rfl hBa
    have hp9 : p ∣ n - 9 := by
      rw [hn9]
      exact dvd_mul_of_dvd_left hp21505 _
    have hpa : p ∣ n - (9 + 2 * p) := by
      have hsub := Nat.dvd_sub hp9 (dvd_mul_left p 2)
      rwa [show n - 9 = (n - (9 + 2 * p)) + 2 * p by omega,
        Nat.add_sub_cancel] at hsub
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hpa, hp9⟩)
      (((hG (9 + 2 * p)).mp hBa).2.2 9 (by omega) (Or.inl hB9))
  refine ⟨hB9, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num⟩
  · exact hreject 19 5 (by norm_num) (by norm_num) (by norm_num)
  · exact hreject 31 11 (by norm_num) (by norm_num) (by norm_num)
  · exact hreject 43 17 (by norm_num) (by norm_num) (by norm_num)
  · exact hreject 55 23 (by norm_num) (by norm_num) (by norm_num)
  · exact hquarter 19 (by norm_num)
  · exact hquarter 31 (by norm_num)
  · exact hquarter 43 (by norm_num)
  · exact hquarter 55 (by norm_num)

#print axioms quarter_forced_of_no_eligible_predecessor
#print axioms owner_target_lt
#print axioms owner_witness_prod_dvd
#print axioms owner_witness_prod_le
#print axioms owner_charge_le_card_div
#print axioms owner_pow_card_le
#print axioms owner_interval_charge_le_twelve
#print axioms owner_charge_one_fails_unbounded

end Erdos460.HalfRough
