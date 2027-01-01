import PacketCRT
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Why the bottom scale has to move

For any fixed bottom A, a bounded set of primes above A suffices to
defeat every choice of one residue for each odd prime below A. Hence a
packet with every least blocker below A has bounded length at this A.
-/

namespace PrimeShellPath

open Finset

/-- Avoid one specified residue at each of finitely many odd primes.
The avoiding residues must also be units to apply Dirichlet's theorem. -/
theorem prime_avoiding_residues (A : ℕ) (P : Finset ℕ)
    (hp : ∀ q ∈ P, q.Prime ∧ 3 ≤ q) (m : ℕ) :
    ∃ t > A, t.Prime ∧ ∀ q ∈ P, t % q ≠ m % q := by
  let c (q : ℕ) := if m % q = 1 then 2 else 1
  obtain ⟨a, ha⟩ := packet_residues P c fun q h => (hp q h).1
  have hc : ∀ q ∈ P, a % q ≠ 0 ∧ a % q ≠ m % q := by
    intro q hq
    have h3 := (hp q hq).2
    have he : a % q = c q % q := ha q hq
    have hlt : c q < q := by unfold c; split <;> omega
    rw [Nat.mod_eq_of_lt hlt] at he
    rw [he]
    unfold c
    split <;> omega
  have hM : 0 < ∏ q ∈ P, q := prod_pos fun q h => (hp q h).1.pos
  have hcop : a.Coprime (∏ q ∈ P, q) := by
    apply coprime_packet_prod
    intro q hq
    exact ((hp q hq).1.coprime_iff_not_dvd.mpr
      (fun hd => (hc q hq).1 (Nat.mod_eq_zero_of_dvd hd))).symm
  obtain ⟨t, hA, ht, he⟩ := Nat.forall_exists_prime_gt_and_modEq A hM.ne' hcop
  refine ⟨t, hA, ht, fun q hq => ?_⟩
  have heq : t % q = a % q := he.of_dvd (dvd_prod_of_mem (fun x : ℕ => x) hq)
  rw [heq]
  exact (hc q hq).2

/-- The possible odd blocking primes below A. -/
def smallBlockers (A : ℕ) : Finset ℕ :=
  (range A).filter fun q => q.Prime ∧ 3 ≤ q

private theorem small_blocker_residue {A G n t : ℕ} (hA : 3 ≤ A)
    (hn : G * A < n) (he : 2 ∣ n) (ht : t ∈ packetPrimes A G)
    (hsmall : pred n t < A) :
    ∃ q ∈ smallBlockers A, t % q = n % q := by
  obtain ⟨hi, hlo, htp⟩ := mem_filter.mp ht
  have hhi := mem_range.mp hi
  let q := pred n t
  have hd : q ∣ n - t := Nat.minFac_dvd _
  have hq : q.Prime := Nat.minFac_prime (by omega : n - t ≠ 1)
  have hne : q ≠ 2 := by
    intro hh
    rw [hh] at hd
    have h2 := Nat.dvd_sub he hd
    rw [show n - (n - t) = t by omega] at h2
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two htp).mp h2
    omega
  have h3 : 3 ≤ q := by have := hq.two_le; omega
  exact ⟨q, mem_filter.mpr ⟨mem_range.mpr hsmall, hq, h3⟩,
    (Nat.modEq_iff_dvd' (by omega : t ≤ n)).mpr hd⟩

/-- Exact finite test. Search one period of the odd primes below A.
An admissible class lifts to arbitrarily late even endpoints, with residue
one at every target prime. -/
theorem packet_residue_iff (A G : ℕ) (hA : 3 ≤ A) :
    (∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ G * A < n ∧ 2 ∣ n ∧
      ∀ t ∈ packetPrimes A G, ¬t ∣ n ∧ pred n t < A) ↔
    (∃ m < ∏ q ∈ smallBlockers A, q, ∀ t ∈ packetPrimes A G,
      ∃ q ∈ smallBlockers A, t % q = m % q) := by
  let P := smallBlockers A
  let M := ∏ q ∈ P, q
  have hp : ∀ q ∈ P, q.Prime ∧ 3 ≤ q ∧ q < A := by
    intro q h
    obtain ⟨hi, hq, hlo⟩ := mem_filter.mp h
    exact ⟨hq, hlo, mem_range.mp hi⟩
  constructor
  · intro h
    obtain ⟨n, _, hn, he, hb⟩ := h 0
    have hM : 0 < M := prod_pos fun q hq => (hp q hq).1.pos
    refine ⟨n % M, Nat.mod_lt n hM, fun t ht => ?_⟩
    obtain ⟨q, hq, heq⟩ := small_blocker_residue hA hn he ht (hb t ht).2
    have hd : q ∣ M := dvd_prod_of_mem (fun x : ℕ => x) hq
    exact ⟨q, hq, heq.trans (Nat.mod_mod_of_dvd n hd).symm⟩
  · rintro ⟨m, _, hm⟩ N
    have ht : ∀ t ∈ packetPrimes A G, t.Prime ∧ A ≤ t := by
      intro t h
      obtain ⟨_, hlo, hq⟩ := mem_filter.mp h
      exact ⟨hq, hlo⟩
    obtain ⟨n, hn, he, hb⟩ := packet_crt (N + G * A + 1)
      (Q := ∅) (U := ∅) (r := fun _ => m) hA hp (by simp) (by simp) ht
      (fun t h => Or.inr (hm t h)) le_rfl
    exact ⟨n, by omega, by omega, he, fun t h => (hb t h).2⟩

/-- The bound on length is uniform in the endpoint. The offending prime
is a raw target. If it divides the endpoint, full retention already fails.
Otherwise the target need not be rough, since its blocker can be at least A. -/
theorem fixed_bottom_limit (A : ℕ) (hA : 3 ≤ A) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ n : ℕ, 2 ^ k * A < n → 2 ∣ n →
      ∃ t ∈ packetPrimes A (2 ^ k), A ≤ pred n t := by
  let P := smallBlockers A
  have hp : ∀ q ∈ P, q.Prime ∧ 3 ≤ q := fun _ h => (mem_filter.mp h).2
  let M := ∏ q ∈ P, q
  have hM : 0 < M := prod_pos fun q h => (hp q h).1.pos
  let f (m : ℕ) := (prime_avoiding_residues A P hp m).choose
  refine ⟨(range M).sup f, ?_⟩
  intro k hk n hn he
  let t := f (n % M)
  have ht : A < t ∧ t.Prime ∧ ∀ q ∈ P, t % q ≠ n % M % q :=
    (prime_avoiding_residues A P hp (n % M)).choose_spec
  have htk : t ≤ k :=
    (Finset.le_sup (f := f) (mem_range.mpr (Nat.mod_lt n hM))).trans hk
  have hhi : t < 2 ^ k * A := (htk.trans_lt Nat.lt_two_pow_self).trans_le
    (Nat.le_mul_of_pos_right _ (by omega))
  have hmem : t ∈ packetPrimes A (2 ^ k) :=
    mem_filter.mpr ⟨mem_range.mpr hhi, ht.1.le, ht.2.1⟩
  refine ⟨t, hmem, ?_⟩
  by_contra! hsmall
  obtain ⟨q, hq, heq⟩ := small_blocker_residue hA hn he hmem hsmall
  have hd : q ∣ M := dvd_prod_of_mem (fun x : ℕ => x) hq
  exact ht.2.2 q hq (heq.trans (Nat.mod_mod_of_dvd n hd).symm)

end PrimeShellPath

#print axioms PrimeShellPath.prime_avoiding_residues
#print axioms PrimeShellPath.packet_residue_iff
#print axioms PrimeShellPath.fixed_bottom_limit
