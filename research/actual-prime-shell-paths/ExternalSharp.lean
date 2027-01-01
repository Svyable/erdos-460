import ExternalRoots
import ExternalWitness

/-!
# Sharp failure of single-shell recovery

The obstruction is about prime offsets. The endpoint can depend on the
shell. Neither nonprime offsets nor windows growing with a fixed n are
controlled by this construction.
-/

namespace PrimeShellPath
open Finset

/-- For every cutoff there is a later even endpoint keeping all shell
primes and routing all of them outside, exactly from scale six on. -/
theorem full_outside_iff {A : ℕ} (hA : 3 ≤ A) :
    (∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 2 * A < n ∧ 2 ∣ n ∧
      shell n A = (range (2 * A)).filter (fun p => A ≤ p ∧ p.Prime) ∧
      outside n {A} = shell n A ∧ survivors n {A} = ∅) ↔ 6 ≤ A := by
  constructor
  · intro h
    obtain ⟨n, _, hn, he, hs, ho, _⟩ := h 0
    have hS : ∀ B ∈ ({A} : Finset ℕ), 3 ≤ B ∧ 2 * B ≤ n := by
      simpa using And.intro hA hn.le
    by_contra hsmall
    apply full_external_shell_impossible hA (by omega) hn he hs
    intro p hp
    rw [← ho] at hp
    obtain ⟨B, hB, _, hlt⟩ := (external_spec hS (mem_filter.mp hp).1).1
    simpa only [mem_singleton.mp hB] using hlt
  · intro h6 N
    obtain ⟨n, hN, hn, he, hs, hp, ht⟩ := full_external_shell A N h6
    have hr : roots n {A} = shell n A := by simp [roots, ht]
    have hb : ∀ p ∈ shell n A, blocked n p := by
      intro p h
      obtain ⟨hlo, hhi, _, _⟩ := shell_mem h
      exact ⟨by omega, (hp p h).2.trans_le hlo⟩
    refine ⟨n, hN, hn, he, hs, ?_, ?_⟩
    · unfold outside external
      rw [hr]
      apply Finset.ext
      intro p
      simp only [Finset.mem_filter, vertices, Finset.singleton_biUnion]
      exact ⟨fun h => h.1.1, fun h =>
        ⟨⟨h, hb p h⟩, fun hm => (hp p h).2.not_ge (shell_mem hm).1⟩⟩
    · unfold survivors
      rw [hr]
      exact eq_empty_iff_forall_notMem.mpr fun p h =>
        (mem_filter.mp h).2 (hb p (mem_filter.mp h).1)

/-- Both cost inequalities are equalities for actual outside roots at the
inclusive cutoff 2H, H = 4. -/
theorem sharp_external_charge :
    outside 38 {8} = {11, 13} ∧
    (∀ t ∈ outside 38 {8}, gap 38 t = 2 * 4) ∧
    2 * (∏ i ∈ range (outside 38 {8}).card, (max 3 (8 - 8) + 2 * i : ℕ)) = 38 - 8 ∧
    38 - 8 = pred 38 13 * (pred 38 13 + 1) := by
  decide +kernel

-- Empty packet, a rough unit translate, and the same edge changing class.
example : roots 38 ∅ = ∅ := by decide +kernel
example : 5 ∈ survivors 6 {3} := by decide +kernel
example : 13 ∈ cross 38 {4, 8} ∧ 11 ∈ outside 38 {4, 8} := by decide +kernel

end PrimeShellPath

#print axioms PrimeShellPath.full_outside_iff
#print axioms PrimeShellPath.sharp_external_charge
