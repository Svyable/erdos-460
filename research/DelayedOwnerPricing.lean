import research.ChronologicalPincer

/-! Delayed-owner pricing endpoint for Erdős 460(i)/(iii).

Bounded selected weight forces arbitrarily many residual prime probes,
and every blocker of a residual probe is priced: it is at least
fourteen prime steps away, its owner is more than eighteen times
earlier than the probe, and `18*q < K^3*(s+p+18)`.
(i)/(iii) remain open; this is the residual ledger, not closure. -/
open Finset
namespace Erdos460.Chronology

theorem residual18_card_growth (C M : ℝ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ A : Finset ℕ, Greedy true n A →
      weight n A ≤ C → 5 * M < (residual18 n A).card := by
  obtain ⟨N, growth⟩ := residual18_growth C M
  refine ⟨N, fun n hn A G cap => ?_⟩
  have h := growth n hn A G cap
  have bound : mass (centre n) (residual18 n A) ≤ (residual18 n A).card / 5 := by
    unfold mass
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro p hp
    have hp5 : 5 ≤ p := by
      have hd : p ∈ distant18 n (centre n) (cutoff n) A := (Finset.mem_sdiff.mp hp).1
      exact (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1).1
    have hpos : (0:ℝ) < ((centre n + p : ℕ):ℝ) := by
      exact_mod_cast (by omega : 0 < centre n + p)
    have hle : (5:ℝ) ≤ ((centre n + p : ℕ):ℝ) := by
      exact_mod_cast (by omega : 5 ≤ centre n + p)
    calc 1 / ((centre n + p : ℕ):ℝ) ≤ 1 / 5 :=
          one_div_le_one_div_of_le (by norm_num) hle
      _ = (1:ℝ) / 5 := rfl
  have card_eq : (∑ _p ∈ residual18 n A, (1:ℝ) / 5) = (residual18 n A).card / 5 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    ring
  rw [card_eq] at bound
  linarith

theorem residual18_blocker_price {n : ℕ} {A : Finset ℕ}
    (hn : 2 ≤ n) (G : Greedy true n A) {p : ℕ} (hp : p ∈ residual18 n A)
    {m q : ℕ} (hm : m ∈ insert n A) (ear : n - (centre n + p) < m)
    (hq : q.Prime) (qm : q ∣ m) (qp : q ∣ n - (centre n + p)) :
    14 * q ≤ m - (n - (centre n + p)) ∧
    18 * (n - m) < centre n + p ∧
    18 * q < heightK n ^ 3 * (centre n + p + 18) := by
  obtain ⟨h14, h18, hK⟩ := residual18_blockers hn G hp hm ear hq qm qp
  refine ⟨h14, h18, ?_⟩
  have h1 : 18 * q < 18 * (heightK n ^ 3 * (n - m + 1)) :=
    Nat.mul_lt_mul_left (by norm_num) hK
  have h2 : 18 * (heightK n ^ 3 * (n - m + 1)) =
      heightK n ^ 3 * (18 * (n - m) + 18) := by ring
  have h3 : heightK n ^ 3 * (18 * (n - m) + 18) <
      heightK n ^ 3 * (centre n + p + 18) := by
    apply Nat.mul_lt_mul_left _ (by omega)
    exact Nat.pos_of_ne_zero (by positivity)
  omega

end Erdos460.Chronology
#print axioms Erdos460.Chronology.residual18_card_growth
#print axioms Erdos460.Chronology.residual18_blocker_price
