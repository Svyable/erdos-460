/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Finite
import research.VirtualCentre
namespace Erdos460.VirtualCentre
open Finset

/-- On the exact greedy scan, failure of a probe that avoids the early
owners entails a late owner and a large common prime at this same n. -/
theorem late_blocker {n M p Z Y R : ℕ} {A : Finset ℕ}
    (G : Greedy true n A) (hp : p.Prime) (hZ : Z < p)
    (hM : ∀ q : ℕ, q.Prime → q ≤ Z → q ∣ M)
    (ha : 0 < probe n M p ∧ probe n M p < n)
    (hY : ∀ q : ℕ, q.Prime → q ≤ Y → ¬ q ∣ n - probe n M p)
    (hearly : ∀ t ∈ insert n A, n-t ≤ R → Nat.Coprime (n-probe n M p) t)
    (hrej : n-probe n M p ∉ A) :
    ∃ t ∈ A, R < n-t ∧ n-t < probe n M p ∧
      ∃ q : ℕ, q.Prime ∧ Z < q ∧ Y < q ∧
        q ∣ n-probe n M p ∧ q ∣ t := by
  have hzero : Nat.Coprime (n-probe n M p) n :=
    hearly n (mem_insert_self _ _) (by simp)
  have hpos : n-probe n M p ∈ Ico 1 n := mem_Ico.mpr (by omega)
  have he : ∃ t ∈ A, n-probe n M p < t ∧
      ¬ Nat.Coprime (n-probe n M p) t := by
    by_contra! h
    exact hrej (G.2.2 _ hpos (fun _ => hzero) h)
  obtain ⟨t,ht,htlt,hnc⟩ := he
  have htn := (mem_Ico.mp (G.1.1 ht)).2
  have hR : R < n-t := by
    by_contra! h
    exact hnc (hearly t (mem_insert_of_mem ht) h)
  obtain ⟨q,hq,hqZ,hqa,hqt⟩ :=
    blocking_prime_large hp hZ hM ha.2 hnc
  refine ⟨t,ht,hR,by omega,q,hq,hqZ,?_ ,hqa,hqt⟩
  by_contra! h
  exact hY q hq h hqa

/-- Exact selected-probe weight, without replacing n by a larger CRT
representative or counting one selected translate more than once. -/
theorem accepted_mass_le {n M : ℕ} {P A : Finset ℕ}
    (ha : ∀ p ∈ P, probe n M p < n) :
    (∑ p ∈ P.filter (fun p => n-probe n M p ∈ A),
      1 / ((probe n M p : ℕ) : ℝ)) ≤ weight n A := by
  classical
  let good := P.filter (fun p => n-probe n M p ∈ A)
  let I := good.image (fun p => n-probe n M p)
  have hsub : I ⊆ A := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hp).2
  have hinj : ∀ x ∈ good, ∀ y ∈ good,
      n-probe n M x = n-probe n M y → x = y := by
    intro x hx y hy h
    have hxa := ha x (mem_filter.mp hx).1
    have hya := ha y (mem_filter.mp hy).1
    unfold probe at *
    omega
  change (∑ p ∈ good, 1 / ((probe n M p : ℕ) : ℝ)) ≤ weight n A
  calc
    _ = ∑ m ∈ I, 1 / ((n-m : ℕ) : ℝ) := by
      symm
      unfold I
      rw [sum_image]
      · apply sum_congr rfl
        intro p hp
        have h := ha p (mem_filter.mp hp).1
        rw [show n-(n-probe n M p) = probe n M p by omega]
      · exact hinj
    _ ≤ weight n A := by
      unfold weight
      exact sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)

/-- If the analytic carrier grows while full greedy mass is bounded,
the rejected part necessarily grows as well: both at the very same n. -/
theorem rejected_mass_ge {n M : ℕ} {P A : Finset ℕ}
    (ha : ∀ p ∈ P, probe n M p < n) :
    (∑ p ∈ P, 1 / ((probe n M p : ℕ) : ℝ)) - weight n A ≤
      ∑ p ∈ P.filter (fun p => n-probe n M p ∉ A),
        1 / ((probe n M p : ℕ) : ℝ) := by
  classical
  have h := accepted_mass_le (A := A) ha
  have hsplit := sum_filter_add_sum_filter_not P
      (fun p => n-probe n M p ∈ A) (fun p => (1:ℝ) / (probe n M p:ℝ))
  linarith

/-- The precise rough wall for an individual surviving probe: even if
all primes through Y were excluded, a prime in (Y, a] still defeats it. -/
theorem nonrough_prime {n M p Y : ℕ}
    (hY : ∀ q : ℕ, q.Prime → q ≤ Y → ¬ q ∣ n-probe n M p)
    (hnr : ¬ Rough (n-probe n M p) (probe n M p)) :
    ∃ q : ℕ, q.Prime ∧ Y < q ∧ q ≤ probe n M p ∧ q ∣ n-probe n M p := by
  unfold Rough at hnr
  push Not at hnr
  obtain ⟨q,hq,hd,hqa⟩ := hnr.2
  refine ⟨q,hq,?_ ,hqa,hd⟩
  by_contra! h
  exact hY q hq h hd

#print axioms late_blocker
#print axioms accepted_mass_le
#print axioms rejected_mass_ge
#print axioms nonrough_prime
end Erdos460.VirtualCentre
