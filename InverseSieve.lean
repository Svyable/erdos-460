import Mathlib

namespace InverseSieve

def Realizable (n : ℕ) (S : Finset ℕ) (D : ℕ → ℕ) : Prop :=
  ∀ a ∈ S, 0 < a ∧ a < n ∧ D a ∣ n - a

theorem shared_divisor_gap (n : ℕ) (S : Finset ℕ) (D : ℕ → ℕ)
    (h : Realizable n S D) {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S)
    (hab : a ≤ b) : Nat.gcd (D a) (D b) ∣ b - a := by
  have hda := dvd_trans (Nat.gcd_dvd_left (D a) (D b)) (h a ha).2.2
  have hdb := dvd_trans (Nat.gcd_dvd_right (D a) (D b)) (h b hb).2.2
  have he : (n - a) - (n - b) = b - a := by
    have := (h b hb).2.1
    omega
  rw [← he]
  exact Nat.dvd_sub hda hdb

theorem local_product_capacity (n : ℕ) (S : Finset ℕ) (D : ℕ → ℕ)
    (h : Realizable n S D) {a : ℕ} (ha : a ∈ S) :
    D a ≤ n - a := by
  have hh := h a ha
  exact Nat.le_of_dvd (by omega) hh.2.2

theorem incompatible_gap (n : ℕ) (S : Finset ℕ) (D : ℕ → ℕ)
    {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S) (hab : a < b)
    (hbad : b - a < Nat.gcd (D a) (D b)) :
    ¬ Realizable n S D := by
  intro h
  have hd := shared_divisor_gap n S D h ha hb hab.le
  exact (not_lt_of_ge (Nat.le_of_dvd (by omega) hd)) hbad

end InverseSieve
#print axioms InverseSieve.shared_divisor_gap
#print axioms InverseSieve.local_product_capacity
#print axioms InverseSieve.incompatible_gap
