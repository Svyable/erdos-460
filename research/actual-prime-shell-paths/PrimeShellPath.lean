import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset
open scoped BigOperators
namespace PrimeShellPath

/-- Actual prime offsets in a shell, removing the primes that divide n. -/
def shell (n A : ℕ) : Finset ℕ :=
  (Finset.range (2*A)).filter (fun p => A ≤ p ∧ p.Prime ∧ ¬ p ∣ n)

/-- The internal edges of the least-blocker graph. The other offsets are
rough roots or roots with a blocker below the shell. -/
def targets (n A : ℕ) : Finset ℕ :=
  (shell n A).filter (fun p => A ≤ (n-p).minFac ∧ (n-p).minFac < p)

def pred (n p : ℕ) : ℕ := (n-p).minFac

theorem shell_mem {n A p : ℕ} (hp : p ∈ shell n A) :
    A ≤ p ∧ p < 2*A ∧ p.Prime ∧ ¬ p ∣ n := by
  have h := Finset.mem_filter.mp hp
  exact ⟨h.2.1, Finset.mem_range.mp h.1, h.2.2.1, h.2.2.2⟩

theorem target_mem {n A p : ℕ} (hp : p ∈ targets n A) :
    p ∈ shell n A ∧ A ≤ pred n p ∧ pred n p < p :=
  Finset.mem_filter.mp hp

/-- Actual least blocker of an internal target is another vertex of the
same prime shell. No abstract forest assumption is needed. -/
theorem pred_mem_shell {n A p : ℕ} (hA : 3 ≤ A) (hn : 2*A ≤ n)
    (hp : p ∈ targets n A) : pred n p ∈ shell n A := by
  obtain ⟨hp,hqA,hqp⟩ := target_mem hp
  obtain ⟨_,hpB,hpp,_⟩ := shell_mem hp
  have hne : n-p ≠ 1 := by
    intro he
    have hq : pred n p = 1 := by simp [pred, he]
    omega
  have hprime : (pred n p).Prime := Nat.minFac_prime hne
  have hdvd : pred n p ∣ n-p := Nat.minFac_dvd _
  have hnq : ¬ pred n p ∣ n := by
    intro h
    have hh : pred n p ∣ n-(n-p) := Nat.dvd_sub h hdvd
    have he : n-(n-p) = p := by omega
    rw [he] at hh
    have hEq := (Nat.prime_dvd_prime_iff_eq hprime hpp).mp hh
    omega
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), hqA, hprime, hnq⟩

/-- A target in the same shell is the unique lift of its predecessor's remainder. -/
theorem shell_remainder {n A p q : ℕ} (hn : 2*A ≤ n)
    (hqA : A ≤ q) (hqp : q < p) (hpB : p < 2*A)
    (hdvd : q ∣ n-p) : n % q = p-q := by
  have hpn : p ≤ n := by omega
  calc
    n % q = ((n-p)+p) % q := by rw [Nat.sub_add_cancel hpn]
    _ = p % q := by rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd, zero_add,Nat.mod_mod]
    _ = p-q := by
      rw [Nat.mod_eq_sub_mod hqp.le, Nat.mod_eq_of_lt (by omega : p-q < q)]

/-- The real predecessor map is injective on internal targets; the graph
therefore consists of increasing disjoint paths, never branches. -/
theorem pred_injOn {n A : ℕ} (hn : 2*A ≤ n) :
    Set.InjOn (pred n) (↑(targets n A) : Set ℕ) := by
  intro p hp q hq he
  obtain ⟨hps,hpA,hpp⟩ := target_mem hp
  obtain ⟨hqs,hqA,hqq⟩ := target_mem hq
  have h1 := shell_remainder hn hpA hpp (shell_mem hps).2.1
    (show pred n p ∣ n-p from Nat.minFac_dvd _)
  have h2 := shell_remainder hn hqA hqq (shell_mem hqs).2.1
    (show pred n q ∣ n-q from Nat.minFac_dvd _)
  rw [← he] at h2
  omega

/-- Every path telescopes simultaneously via its finite source and target
complements. This avoids a path enumeration and uses exact cardinalities. -/
theorem boundary_budget (P T : Finset ℕ) (f : ℕ → ℕ) (A : ℕ)
    (hT : T ⊆ P) (hf : ∀ p ∈ T, f p ∈ P)
    (hi : Set.InjOn f (↑T : Set ℕ))
    (hband : ∀ p ∈ P, A ≤ p ∧ p < 2*A) :
    (∑ p ∈ T, ((p : ℤ) - (f p : ℤ))) ≤
      ((P.card-T.card : ℕ) : ℤ) * ((A : ℤ)-1) := by
  let O := T.image f
  have hO : O ⊆ P := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
    exact hf p hp
  have hc : O.card = T.card := Finset.card_image_iff.mpr hi
  have hsum : (∑ q ∈ O, (q : ℤ)) = ∑ p ∈ T, (f p : ℤ) := by
    exact Finset.sum_image (fun p hp q hq he => hi hp hq he)
  have h1 : (∑ p ∈ P \ T, (p : ℤ)) + (∑ p ∈ T, (p : ℤ)) =
      ∑ p ∈ P, (p : ℤ) := Finset.sum_sdiff hT
  have h2 : (∑ p ∈ P \ O, (p : ℤ)) + (∑ p ∈ O, (p : ℤ)) =
      ∑ p ∈ P, (p : ℤ) := Finset.sum_sdiff hO
  have hlo : ((P \ T).card : ℤ) * A ≤ ∑ p ∈ P \ T, (p : ℤ) := by
    calc
      _ = ∑ _p ∈ P \ T, (A : ℤ) := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum (fun p hp => by
        exact_mod_cast (hband p (Finset.mem_sdiff.mp hp).1).1)
  have hhi : (∑ p ∈ P \ O, (p : ℤ)) ≤ ((P \ O).card : ℤ) * (2*(A:ℤ)-1) := by
    calc
      _ ≤ ∑ _p ∈ P \ O, (2*(A:ℤ)-1) := Finset.sum_le_sum (fun p hp => by
        have hh := (hband p (Finset.mem_sdiff.mp hp).1).2
        omega)
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]
  rw [Finset.card_sdiff_of_subset hT] at hlo
  rw [Finset.card_sdiff_of_subset hO, hc] at hhi
  rw [Finset.sum_sub_distrib, ← hsum]
  linarith only [h1,h2,hlo,hhi]

/-- Unconditional upper budget for the ACTUAL internal prime-offset
blocker edges at one endpoint. The complement consists of roots. -/
theorem actual_shell_budget (n A : ℕ) (hA : 3 ≤ A) (hn : 2*A ≤ n) :
    (∑ p ∈ targets n A, ((p : ℤ) - (pred n p : ℤ))) ≤
      (((shell n A).card-(targets n A).card : ℕ) : ℤ) * ((A : ℤ)-1) := by
  apply boundary_budget (shell n A) (targets n A) (pred n) A
  · exact Finset.filter_subset _ _
  · exact fun _ hp => pred_mem_shell hA hn hp
  · exact pred_injOn hn
  · intro p hp
    have h := shell_mem hp
    exact ⟨h.1,h.2.1⟩

/-- At a fixed repeated gap, the exact height bound on the set of
distinct predecessor primes, before introducing logarithms. -/
theorem gap_power_capacity {n A δ : ℕ} (F : Finset ℕ) (hδ : δ < n)
    (hF : ∀ q ∈ F, A ≤ q ∧ q.Prime ∧ q ∣ n-δ) :
    A^F.card ≤ n-δ := by
  have hsub : F ⊆ (n-δ).primeFactors := by
    intro q hq
    exact Nat.mem_primeFactors.mpr ⟨(hF q hq).2.1,(hF q hq).2.2,by omega⟩
  have hdvd : (∏ q ∈ F,q) ∣ n-δ :=
    dvd_trans (prod_dvd_prod_of_subset _ _ _ hsub) (Nat.prod_primeFactors_dvd _)
  have hl : A^F.card ≤ ∏ q ∈ F,q := by
    calc
      _ = ∏ _q ∈ F,A := by simp
      _ ≤ _ := Finset.prod_le_prod (fun q hq => (hF q hq).1)
  exact hl.trans (Nat.le_of_dvd (by omega) hdvd)

end PrimeShellPath
#print axioms PrimeShellPath.pred_mem_shell
#print axioms PrimeShellPath.pred_injOn
#print axioms PrimeShellPath.actual_shell_budget
#print axioms PrimeShellPath.gap_power_capacity
