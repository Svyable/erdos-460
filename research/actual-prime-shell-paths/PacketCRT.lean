import PrimeShellPath
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.ModEq

/-!
# Simultaneous realization of a finite blocking pattern

Use a shared residue for each prime of P. Give each remaining target a
different prime of Q. The targets are larger than both sets of blockers,
so all of them can simultaneously be assigned residue one. This preserves
the entire prime packet. The actual predecessor can be even smaller than
the assigned blocker.
-/

namespace PrimeShellPath

open Finset

theorem coprime_packet_prod {p : ℕ} {S : Finset ℕ}
    (h : ∀ q ∈ S, p.Coprime q) : p.Coprime (∏ q ∈ S, q) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert q S hq ih =>
    rw [prod_insert hq, Nat.coprime_mul_iff_right]
    exact ⟨h q (mem_insert_self _ _), ih fun i hi => h i (mem_insert_of_mem hi)⟩

theorem packet_residues (S : Finset ℕ) (c : ℕ → ℕ)
    (hS : ∀ p ∈ S, p.Prime) : ∃ k : ℕ, ∀ p ∈ S, k ≡ c p [MOD p] := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert p S hp ih =>
    obtain ⟨k, hk⟩ := ih (fun q hq => hS q (mem_insert_of_mem hq))
    have hcop : p.Coprime (∏ q ∈ S, q) := by
      apply coprime_packet_prod
      intro q hq
      apply (Nat.coprime_primes (hS p (mem_insert_self _ _))
        (hS q (mem_insert_of_mem hq))).mpr
      exact fun he => hp (he.symm ▸ hq)
    obtain ⟨m, hmp, hmk⟩ := Nat.chineseRemainder hcop (c p) k
    refine ⟨m, fun q hq => ?_⟩
    rcases mem_insert.mp hq with rfl | h
    · exact hmp
    · exact (hmk.of_dvd (dvd_prod_of_mem (fun a : ℕ => a) h)).trans (hk q h)

/-- A finite packet has arbitrarily late, even realizations whenever
the number of uncovered targets fits the unused supply Q. Every actual
least divisor falls below the same lower cutoff A. -/
theorem packet_crt {A : ℕ} (N : ℕ) {T P Q U : Finset ℕ} {r : ℕ → ℕ}
    (hA : 3 ≤ A)
    (hP : ∀ p ∈ P, p.Prime ∧ 3 ≤ p ∧ p < A)
    (hQ : ∀ p ∈ Q, p.Prime ∧ 3 ≤ p ∧ p < A)
    (hd : Disjoint P Q) (hT : ∀ t ∈ T, t.Prime ∧ A ≤ t)
    (hcover : ∀ t ∈ T, t ∈ U ∨ ∃ p ∈ P, t % p = r p % p)
    (hsize : U.card ≤ Q.card) :
    ∃ n : ℕ, N ≤ n ∧ 2 ∣ n ∧ ∀ t ∈ T, t + 2 ≤ n ∧ ¬t ∣ n ∧ pred n t < A := by
  classical
  obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset
    (α := ↥U) (s := Q) (by simpa only [Fintype.card_coe] using hsize)
  let v := Function.extend f (fun u : ↥U => u.val) (fun _ => 0)
  let c (q : ℕ) := if q = 2 then 0 else if A ≤ q then 1 else if q ∈ P then r q else v q
  let S := insert 2 ((P ∪ Q) ∪ T)
  have hS : ∀ p ∈ S, p.Prime := by
    intro p hp
    simp only [S, mem_insert, mem_union] at hp
    rcases hp with rfl | (h | h) | h
    · exact Nat.prime_two
    · exact (hP p h).1
    · exact (hQ p h).1
    · exact (hT p h).1
  obtain ⟨k, hk⟩ := packet_residues S c hS
  let M := ∏ p ∈ S, p
  let B := N + 2 + ∑ t ∈ T, t
  let n := M * B + k
  have hM : 0 < M := Finset.prod_pos fun p hp => (hS p hp).pos
  have hn : N + 2 + (∑ t ∈ T, t) ≤ n :=
    (Nat.le_mul_of_pos_left B hM).trans (Nat.le_add_right _ _)
  have hres : ∀ p ∈ S, n % p = c p % p := by
    intro p hp
    have hmod : n ≡ k [MOD M] := Nat.ModEq.modulus_mul_add
    exact (hmod.of_dvd (dvd_prod_of_mem (fun a : ℕ => a) hp)).trans (hk p hp)
  have he : 2 ∣ n :=
    Nat.dvd_of_mod_eq_zero (by rw [hres 2 (mem_insert_self _ _)]; simp [c])
  refine ⟨n, by omega, he, fun t ht => ?_⟩
  obtain ⟨htp, hAt⟩ := hT t ht
  have ht2 : t + 2 ≤ n := by
    have ht' : t ≤ ∑ x ∈ T, x :=
      Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) ht
    omega
  refine ⟨ht2, ?_, ?_⟩
  · have ho := hres t (by simp [S, ht])
    rw [show c t = 1 by simp [c, show t ≠ 2 by omega, hAt],
        Nat.mod_eq_of_lt htp.one_lt] at ho
    exact fun h => Nat.one_ne_zero (ho.symm.trans (Nat.mod_eq_zero_of_dvd h))
  · have hb : ∃ p : ℕ, 3 ≤ p ∧ p < A ∧ t % p = n % p := by
      rcases hcover t ht with hu | ⟨p, hp, htp'⟩
      · let u : ↥U := ⟨t, hu⟩
        have hq : f u ∈ Q := hf ⟨u, rfl⟩
        obtain ⟨_, h3, hlt⟩ := hQ _ hq
        have hnot : f u ∉ P := fun h => disjoint_left.mp hd h hq
        have hv : v (f u) = t := f.injective.extend_apply _ _ u
        refine ⟨f u, h3, hlt, ?_⟩
        rw [hres (f u) (by simp [S, hq])]
        simp only [c, ite_eq_right (show f u ≠ 2 by omega), ite_eq_right hlt.not_ge, ite_eq_right hnot, hv]
      · obtain ⟨_, h3, hlt⟩ := hP _ hp
        refine ⟨p, h3, hlt, ?_⟩
        rw [hres p (by simp [S, hp])]
        simpa only [c, ite_eq_right (show p ≠ 2 by omega), ite_eq_right hlt.not_ge, ite_eq_left hp] using htp'
    obtain ⟨p, h3, hlt, hmod⟩ := hb
    have hdvd : p ∣ n - t := (Nat.modEq_iff_dvd' (by omega : t ≤ n)).mp hmod
    exact (Nat.minFac_le_of_dvd (by omega : 2 ≤ p) hdvd).trans_lt hlt

/-- The raw prime interval, before discarding divisors of the endpoint. -/
def packetPrimes (A G : ℕ) : Finset ℕ :=
  (range (G * A)).filter fun t => A ≤ t ∧ t.Prime

end PrimeShellPath

#print axioms PrimeShellPath.packet_crt
#print axioms PrimeShellPath.coprime_packet_prod
#print axioms PrimeShellPath.packet_residues
