/-
Erdős 460(iii), short-range lemmas: killing a band of offsets with small
primes is exactly a run of integers that share a factor with the primorial
(a Jacobsthal run). Certificates for the modulus 13# = 30030.

INTERNAL RESULT. Supporting lemmas for the 460(iii) attack. Nothing here is a
submission or a proof of any FC statement.
-/
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

namespace Erdos460.ShortRange

open Finset

/-- FC's `Proper n a` (FormalConjectures/ErdosProblems/460.lean): some prime
`p ≤ a` divides `n - a`. Stated here verbatim so that this file needs only a
narrow slice of Mathlib; `Rough n a` is `¬ Proper n a`. -/
def Proper (n a : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ p ≤ a ∧ p ∣ n - a

/-- The band of offsets `[s, s + L)` is killed for `n` by the primes in `Q`. -/
def Killed (Q : Finset ℕ) (n s L : ℕ) : Prop :=
  ∀ a, s ≤ a → a < s + L → ∃ p ∈ Q, p ∣ n - a

/-- A run of `L` consecutive integers starting at `m`, each divisible by some
prime of `Q`. -/
def Run (Q : Finset ℕ) (m L : ℕ) : Prop :=
  ∀ i, i < L → ∃ p ∈ Q, p ∣ m + i

/-- **Band killing ⇔ Jacobsthal run.** Some representative `n ≥ s + L`
kills the band `[s, s+L)` with the primes of `Q` iff some run of `L`
consecutive integers is covered by the primes of `Q`. -/
theorem exists_killed_iff_exists_run (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) (s L : ℕ) :
    (∃ n, s + L ≤ n ∧ Killed Q n s L) ↔ ∃ m, Run Q m L := by
  constructor
  · rintro ⟨n, hn, hk⟩
    refine ⟨n + 1 - (s + L), fun i hi => ?_⟩
    obtain ⟨p, hp, hd⟩ := hk (s + L - 1 - i) (by omega) (by omega)
    refine ⟨p, hp, ?_⟩
    have : n - (s + L - 1 - i) = n + 1 - (s + L) + i := by omega
    rwa [this] at hd
  · rintro ⟨m, hm⟩
    set K := ∏ p ∈ Q, p with hKdef
    have hK : 1 ≤ K := Finset.prod_pos (fun p hp => (hQ p hp).pos)
    refine ⟨m + K + (s + L) - 1, by omega, fun a ha1 ha2 => ?_⟩
    obtain ⟨p, hp, hd⟩ := hm (s + L - 1 - a) (by omega)
    refine ⟨p, hp, ?_⟩
    have : m + K + (s + L) - 1 - a = (m + (s + L - 1 - a)) + K := by omega
    rw [this]
    exact Nat.dvd_add hd (Finset.dvd_prod_of_mem _ hp)

/-- A killed band with primes no larger than its start consists of proper
offsets in FC's sense (so none of them is rough). -/
theorem proper_of_killed {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime) {y n s L : ℕ}
    (hy : ∀ p ∈ Q, p ≤ y) (hys : y ≤ s) (hk : Killed Q n s L) :
    ∀ a, s ≤ a → a < s + L → Proper n a := by
  intro a h1 h2
  obtain ⟨p, hp, hd⟩ := hk a h1 h2
  exact ⟨p, hQ p hp, le_trans (hy p hp) (le_trans hys h1), hd⟩

/-- **Primorial obstruction.** If every prime `≤ y` divides `n` (e.g. `y# ∣ n`),
then every offset `2 ≤ a ≤ y` is proper for `n`. So for such `n` the rough
sum restricted to `a ≤ y` is exactly the forced term `a = 1`, and any
divergence of the rough sum must come from offsets above `y`. -/
theorem proper_of_small_primes_dvd {n y : ℕ}
    (hn : ∀ p, p.Prime → p ≤ y → p ∣ n) {a : ℕ} (ha2 : 2 ≤ a) (hay : a ≤ y) :
    Proper n a := by
  have ha1 : a ≠ 1 := by omega
  have hp := Nat.minFac_prime ha1
  have hle := Nat.minFac_le (show 0 < a by omega)
  exact ⟨a.minFac, hp, hle, Nat.dvd_sub (hn _ hp (le_trans hle hay)) (Nat.minFac_dvd a)⟩

/-- The primes up to 13. -/
def Q13 : Finset ℕ := {2, 3, 5, 7, 11, 13}

theorem Q13_prime : ∀ p ∈ Q13, p.Prime := by
  intro p hp
  simp only [Q13, mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem Q13_le : ∀ p ∈ Q13, p ≤ 13 := by
  intro p hp
  simp only [Q13, mem_insert, mem_singleton] at hp
  omega

theorem prod_Q13 : ∏ p ∈ Q13, p = 30030 := by decide

/-- Certificate: `30042 ≡ 12 (mod 30030)` kills the band `[14, 28)` using
the primes `≤ 13`. -/
theorem killed_30042 : Killed Q13 30042 14 14 := by
  intro a h1 h2
  interval_cases a <;> decide

/-- **Every** `n ≡ 12 (mod 30030)` with `n ≥ 28` makes all offsets
`14 ≤ a ≤ 27` proper (none is rough). -/
theorem proper_of_mod_30030 (k a : ℕ) (hk : 1 ≤ k) (h1 : 14 ≤ a) (h2 : a < 28) :
    Proper (30030 * k + 12) a := by
  obtain ⟨p, hp, hd⟩ := killed_30042 a h1 h2
  refine ⟨p, Q13_prime p hp, le_trans (Q13_le p hp) (by omega), ?_⟩
  have hpK : p ∣ 30030 := prod_Q13 ▸ Finset.dvd_prod_of_mem _ hp
  have : 30030 * k + 12 - a = 30030 * (k - 1) + (30042 - a) := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    omega
  rw [this]
  exact Nat.dvd_add (Dvd.dvd.mul_right hpK _) hd

/-- Certificate: the 21 integers `9440, …, 9460` are each divisible by a
prime `≤ 13` (a Jacobsthal run of length 21 for `13#`). -/
theorem run_9440 : Run Q13 9440 21 := by
  intro i hi
  interval_cases i <;> decide

/-- Hence some residue kills a band of 21 consecutive offsets above 13, with
every offset proper. -/
theorem exists_band21_proper (s : ℕ) (hs : 13 ≤ s) :
    ∃ n, s + 21 ≤ n ∧ ∀ a, s ≤ a → a < s + 21 → Proper n a := by
  obtain ⟨n, hn, hk⟩ :=
    (exists_killed_iff_exists_run Q13 Q13_prime s 21).2 ⟨9440, run_9440⟩
  exact ⟨n, hn, proper_of_killed Q13_prime Q13_le hs hk⟩

/-- Executable check that every window of 22 consecutive integers in one
period of 30030 contains an integer coprime to 30030. -/
def noRun22 : Bool :=
  (List.range 30030).all fun m => (List.range 22).any fun i => Nat.gcd (m + i) 30030 == 1

theorem noRun22_true : noRun22 = true := by
  decide +kernel

theorem exists_coprime_in_22 (m : ℕ) : ∃ i, i < 22 ∧ Nat.Coprime (m + i) 30030 := by
  have h := noRun22_true
  unfold noRun22 at h
  rw [List.all_eq_true] at h
  have hm := h (m % 30030) (List.mem_range.mpr (Nat.mod_lt _ (by norm_num)))
  rw [List.any_eq_true] at hm
  obtain ⟨i, hi, hg⟩ := hm
  refine ⟨i, List.mem_range.mp hi, ?_⟩
  have hg' : Nat.gcd (m % 30030 + i) 30030 = 1 := by simpa using hg
  unfold Nat.Coprime
  rw [Nat.gcd_comm, Nat.gcd_rec] at hg' ⊢
  rwa [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod] at hg'

/-- No run of 22: Jacobsthal's `j(13#) = 22` upper half. -/
theorem no_run22 (m : ℕ) : ¬ Run Q13 m 22 := by
  intro hr
  obtain ⟨i, hi, hc⟩ := exists_coprime_in_22 m
  obtain ⟨p, hp, hd⟩ := hr i hi
  have hpK : p ∣ 30030 := prod_Q13 ▸ Finset.dvd_prod_of_mem _ hp
  have h1 : p ∣ Nat.gcd (m + i) 30030 := Nat.dvd_gcd hd hpK
  rw [hc] at h1
  exact (Q13_prime p hp).one_lt.ne' (Nat.dvd_one.mp h1)

/-- **`j(13#) = 22`:** with the primes `≤ 13`, no residue kills 22 consecutive
offsets, while some residue kills 21 (`exists_band21_proper`). -/
theorem no_band22_killed (n s : ℕ) (hn : s + 22 ≤ n) : ¬ Killed Q13 n s 22 := by
  intro hk
  obtain ⟨m, hm⟩ := (exists_killed_iff_exists_run Q13 Q13_prime s 22).1 ⟨n, hn, hk⟩
  exact no_run22 m hm

/-- Executable count of the residues `r (mod 30030)` that kill the band
`[14, 28)` with the primes `≤ 13`. -/
def killers14_28 : List ℕ :=
  (List.range 30030).filter fun r =>
    (List.range 14).all fun j => [2, 3, 5, 7, 11, 13].any fun p => (r + 30030 - (14 + j)) % p == 0

/-- Exactly 72 residues modulo 30030 kill the band `[14, 28)` (kernel-checked). -/
theorem killers14_28_length : killers14_28.length = 72 := by
  decide +kernel

theorem twelve_mem_killers : 12 ∈ killers14_28 := by
  decide +kernel

end Erdos460.ShortRange
