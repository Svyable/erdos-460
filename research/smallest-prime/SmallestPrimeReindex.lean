module

public import Finite

@[expose] public section

/-!
# Erdős 460(iii): the rough sum indexed by smallest primes

Internal research note, not a submission. `erdos_460.parts.iii` stays open.

A rough translate `m = n - a` (no prime `p ≤ a` divides `m`) with `m ≥ 2` is
determined by its smallest prime factor `p`: since `p > a`, the offset is
`a = n % p`, and `m = p * (n / p)`. Conversely, a prime `p < n` with `p ∤ n`
gives a rough translate exactly when `n / p` has no prime factor below `p`.
So the forced rough mass is a sum over primes:

  `weight n (roughSet n) = 1/(n-1) + ∑_{p ∈ owners n} 1/(n % p)`  (for `n ≥ 2`).

Everything here is unconditional and finite.
-/

open scoped BigOperators

set_option autoImplicit false

namespace SmallestPrimeReindex

open Erdos460

/-- Primes `p < n` with `p ∤ n` such that `n / p` has no prime factor below `p`.
These are exactly the smallest prime factors of the rough translates `m ≥ 2`. -/
noncomputable def owners (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range n).filter fun p ↦
    p.Prime ∧ 0 < n % p ∧ ∀ q : ℕ, q.Prime → q ∣ n / p → p ≤ q

/-- The translate owned by a prime. -/
def own (n p : ℕ) : ℕ := n - n % p

theorem own_eq_mul (n p : ℕ) : own n p = p * (n / p) := by
  unfold own
  have h := Nat.mod_add_div n p
  omega

/-- If `p ∣ m ≤ n` and `n - m < p`, then the offset is the residue `n % p`. -/
theorem mod_eq_sub_of_dvd {n m p : ℕ} (hpm : p ∣ m) (hm : m ≤ n)
    (hlt : n - m < p) : n % p = n - m := by
  have h1 : n = (n - m) + m := (Nat.sub_add_cancel hm).symm
  have h2 : n % p = ((n - m) + m) % p := by rw [← h1]
  rw [h2, Nat.add_mod, Nat.mod_eq_zero_of_dvd hpm, add_zero, Nat.mod_mod,
    Nat.mod_eq_of_lt hlt]

theorem mem_owners {n p : ℕ} :
    p ∈ owners n ↔
      p < n ∧ p.Prime ∧ 0 < n % p ∧ ∀ q : ℕ, q.Prime → q ∣ n / p → p ≤ q := by
  classical
  unfold owners
  simp only [Finset.mem_filter, Finset.mem_range]

/-- An owned translate is rough, lies in `[2, n)`, and has the owner as its
smallest prime factor. -/
theorem own_spec {n p : ℕ} (hp : p ∈ owners n) :
    own n p ∈ roughSet n ∧ own n p ≠ 1 ∧ (own n p).minFac = p := by
  classical
  obtain ⟨hpn, hpp, hpos, hsmall⟩ := mem_owners.mp hp
  have hp2 := hpp.two_le
  have hdivpos : 0 < n / p := Nat.div_pos (by omega) hpp.pos
  have hmul := own_eq_mul n p
  have hlt : n % p < p := Nat.mod_lt n hpp.pos
  have hle : n % p ≤ n := Nat.mod_le n p
  have hmge : p ≤ own n p := by
    rw [hmul]
    exact Nat.le_mul_of_pos_right _ hdivpos
  have hmlt : own n p < n := by unfold own; omega
  have hsub : n - own n p = n % p := by unfold own; omega
  -- every prime factor of the translate is at least `p`
  have hfac : ∀ q : ℕ, q.Prime → q ∣ own n p → p ≤ q := by
    intro q hq hqd
    rw [hmul] at hqd
    rcases (Nat.Prime.dvd_mul hq).mp hqd with h | h
    · exact Nat.le_of_eq ((Nat.prime_dvd_prime_iff_eq hq hpp).mp h).symm
    · exact hsmall q hq h
  have hne1 : own n p ≠ 1 := by omega
  refine ⟨?_, hne1, ?_⟩
  · unfold roughSet
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hmlt⟩, ?_⟩
    right
    intro q hq hqd
    rw [hsub]
    exact lt_of_lt_of_le hlt (hfac q hq hqd)
  · have hmf : (own n p).minFac ∣ own n p := Nat.minFac_dvd _
    have hmfp : (own n p).minFac.Prime := Nat.minFac_prime hne1
    have h1 : p ≤ (own n p).minFac := hfac _ hmfp hmf
    have hpd : p ∣ own n p := by rw [hmul]; exact dvd_mul_right _ _
    have h2 : (own n p).minFac ≤ p := Nat.minFac_le_of_dvd hp2 hpd
    omega

/-- The smallest prime factor of a rough translate `m ≥ 2` is an owner,
and it owns `m`. -/
theorem minFac_spec {n m : ℕ} (hm : m ∈ roughSet n) (hm1 : m ≠ 1) :
    m.minFac ∈ owners n ∧ own n m.minFac = m := by
  classical
  unfold roughSet at hm
  obtain ⟨hmI, hr⟩ := Finset.mem_filter.mp hm
  obtain ⟨hm0, hmn⟩ := Finset.mem_Ico.mp hmI
  set p := m.minFac with hpdef
  have hpp : p.Prime := Nat.minFac_prime hm1
  have hpm : p ∣ m := Nat.minFac_dvd m
  have hrough : ∀ q : ℕ, q.Prime → q ∣ m → n - m < q := by
    rcases hr with h | h
    · exact (hm1 h).elim
    · exact h
  have hgap : n - m < p := hrough p hpp hpm
  have hmod : n % p = n - m := mod_eq_sub_of_dvd hpm (by omega) hgap
  have hown : own n p = m := by unfold own; omega
  refine ⟨?_, hown⟩
  have hple : p ≤ m := Nat.minFac_le (by omega)
  refine mem_owners.mpr ⟨by omega, hpp, by omega, ?_⟩
  intro q hq hqd
  have hmeq : m = p * (n / p) := by rw [← own_eq_mul, hown]
  have hqm : q ∣ m := by rw [hmeq]; exact Dvd.dvd.mul_left hqd p
  exact Nat.minFac_le_of_dvd hq.two_le hqm

/-- The translate `1` is rough exactly when `n ≥ 2`. -/
theorem roughSet_filter_one (n : ℕ) :
    (roughSet n).filter (fun m ↦ m = 1) = if 1 < n then {1} else ∅ := by
  classical
  ext m
  unfold roughSet
  split_ifs with h
  · simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
    constructor
    · rintro ⟨_, h1⟩
      exact h1
    · rintro rfl
      exact ⟨⟨⟨le_refl 1, h⟩, Or.inl rfl⟩, rfl⟩
  · simp only [Finset.mem_filter, Finset.mem_Ico, Finset.notMem_empty, iff_false]
    rintro ⟨⟨⟨_, hmn⟩, _⟩, rfl⟩
    exact h hmn

/-- **Smallest-prime reindexing.** The forced rough mass of Erdős 460(iii),
in the repository's translated coordinates, is a sum over owner primes. -/
theorem forced_weight_eq_owner_sum (n : ℕ) :
    weight n (roughSet n) =
      (if 1 < n then 1 / ((n - 1 : ℕ) : ℝ) else 0) +
        ∑ p ∈ owners n, 1 / ((n % p : ℕ) : ℝ) := by
  classical
  unfold weight
  rw [← Finset.sum_filter_add_sum_filter_not (roughSet n) (fun m ↦ m = 1)]
  congr 1
  · rw [roughSet_filter_one]
    split_ifs with h
    · simp
    · simp
  · symm
    refine Finset.sum_nbij' (fun p ↦ own n p) (fun m ↦ m.minFac) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      try simp only [Finset.mem_coe] at hp ⊢
      obtain ⟨h1, h2, _⟩ := own_spec hp
      exact Finset.mem_filter.mpr ⟨h1, h2⟩
    · intro m hm
      try simp only [Finset.mem_coe] at hm ⊢
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hm
      exact (minFac_spec h1 h2).1
    · intro p hp
      try simp only [Finset.mem_coe] at hp
      exact (own_spec hp).2.2
    · intro m hm
      try simp only [Finset.mem_coe] at hm
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hm
      exact (minFac_spec h1 h2).2
    · intro p _
      have hsub : n - own n p = n % p := by
        unfold own
        have := Nat.mod_le n p
        omega
      show (1 : ℝ) / ((n % p : ℕ) : ℝ) = 1 / ((n - own n p : ℕ) : ℝ)
      rw [hsub]

/-- An owner `p` with `p * p > n` has `n / p = 1`: the owners above `√n` are
exactly the primes in `(n/2, n)`. -/
theorem owner_large {n p : ℕ} (hp : p ∈ owners n) (hpp2 : n < p * p) :
    n / p = 1 := by
  obtain ⟨hpn, hpp, _, hsmall⟩ := mem_owners.mp hp
  have hlt : n / p < p := (Nat.div_lt_iff_lt_mul hpp.pos).mpr hpp2
  have hpos : 0 < n / p := Nat.div_pos (by omega) hpp.pos
  by_contra hne1
  have hq := Nat.minFac_prime hne1
  have h1 := hsmall _ hq (Nat.minFac_dvd _)
  have h2 := Nat.minFac_le hpos
  omega

end SmallestPrimeReindex

#print axioms SmallestPrimeReindex.own_spec
#print axioms SmallestPrimeReindex.minFac_spec
#print axioms SmallestPrimeReindex.forced_weight_eq_owner_sum
#print axioms SmallestPrimeReindex.owner_large
