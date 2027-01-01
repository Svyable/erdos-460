import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Prime supply for a simultaneous packet -/

namespace PrimeShellPath

open Finset Real

/-- Bound any prime targets in [A, G A) by the number of available primes
at most A. Both Chebyshev estimates are finite inequalities. -/
theorem packet_count_upper {A G : ℕ} {T : Finset ℕ} (hA : 4 ≤ A)
    (hT : ∀ t ∈ T, t.Prime ∧ A ≤ t ∧ t < G * A) :
    T.card ≤ 2 * G * (Nat.primesLE A).card := by
  have hlog : 0 < log (A : ℝ) :=
    log_pos (by exact_mod_cast (show 1 < A by omega))
  have hsub : T ⊆ Nat.primesLE (G * A) :=
    fun t ht => Nat.mem_primesLE.mpr ⟨(hT t ht).2.2.le, (hT t ht).1⟩
  have hlow := (div_le_iff₀ hlog).mp (Chebyshev.pi_ge_of_four_le hA)
  have h4 : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, log_mul (by norm_num) (by norm_num), two_mul]
  have h : (T.card : ℝ) * log A ≤
      (2 * (G : ℝ) * (Nat.primeCounting A : ℝ)) * log A := by
    calc
      _ = ∑ _t ∈ T, log (A : ℝ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ t ∈ T, log (t : ℝ) := by
        apply sum_le_sum
        intro t ht
        exact log_le_log (by exact_mod_cast (show 0 < A by omega))
          (by exact_mod_cast (hT t ht).2.1)
      _ ≤ ∑ t ∈ Nat.primesLE (G * A), log (t : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hsub fun t _ _ => log_natCast_nonneg t
      _ = Chebyshev.theta (↑(G * A) : ℝ) :=
        (Chebyshev.theta_eq_sum_primesLE_log (G * A)).symm
      _ ≤ log 4 * (↑(G * A) : ℝ) := Chebyshev.theta_le_log4_mul_x (by positivity)
      _ = 2 * (G : ℝ) * (A * log 2) := by rw [h4, Nat.cast_mul]; ring
      _ ≤ 2 * (G : ℝ) * ((Nat.primeCounting A : ℝ) * log A) :=
        mul_le_mul_of_nonneg_left hlow (by positivity)
      _ = _ := by ring
  rw [Nat.primesLE_card_eq_primeCounting]
  exact_mod_cast (le_of_mul_le_mul_right h hlog)

/-- Eventually at least half the primes at most A are odd, strictly below
A, and unused by the fixed sieve P. -/
theorem packet_reserve (P : Finset ℕ) :
    ∃ A₀ : ℕ, ∀ A ≥ A₀, 4 ≤ A ∧ (∀ p ∈ P, p < A) ∧
      ∃ Q : Finset ℕ, (∀ q ∈ Q, q.Prime ∧ 3 ≤ q ∧ q < A) ∧
        Disjoint P Q ∧ (Nat.primesLE A).card ≤ 2 * Q.card := by
  obtain ⟨m, hm⟩ := Nat.surjective_primeCounting (2 * (P.card + 2))
  refine ⟨m + P.sup id + 4, ?_⟩
  intro A hA
  have hsize : 2 * (P.card + 2) ≤ (Nat.primesLE A).card := by
    rw [Nat.primesLE_card_eq_primeCounting, ← hm]
    exact Nat.monotone_primeCounting (by omega)
  let R := insert A (insert 2 P)
  refine ⟨by omega, ?_, Nat.primesLE A \ R, ?_, ?_, ?_⟩
  · intro p hp
    have hp' : p ≤ P.sup id := Finset.le_sup (f := id) hp
    omega
  · intro q hq
    obtain ⟨hl, hr⟩ := mem_sdiff.mp hq
    obtain ⟨hle, hp⟩ := Nat.mem_primesLE.mp hl
    have hn : q ≠ A := fun e => hr (mem_insert.mpr (.inl e))
    have h₂ : q ≠ 2 := fun e => hr (mem_insert.mpr (.inr (mem_insert.mpr (.inl e))))
    have := hp.two_le
    exact ⟨hp, by omega, by omega⟩
  · exact disjoint_left.mpr fun _ hp hq =>
      (mem_sdiff.mp hq).2 (mem_insert_of_mem (mem_insert_of_mem hp))
  · have hr : R.card ≤ P.card + 2 :=
      (card_insert_le A _).trans (Nat.succ_le_succ (card_insert_le 2 P))
    have hs : (Nat.primesLE A).card ≤ (Nat.primesLE A \ R).card + R.card :=
      card_le_card_sdiff_add_card
    omega

end PrimeShellPath

#print axioms PrimeShellPath.packet_count_upper
#print axioms PrimeShellPath.packet_reserve
