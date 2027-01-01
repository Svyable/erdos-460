import Mathlib.NumberTheory.Bertrand
import ExternalRoots
import PacketSieve
import PacketCRT
import PacketCapacity

/-!
# Fully blocked consecutive shells at a common endpoint

Fix any finite expansion factor G. At every sufficiently large scale A,
arbitrarily late even endpoints retain all primes t in [A, G A), yet
the least prime factor of every n - t is below A. The threshold may
depend on G. The construction does not control how large n must be.
-/

namespace PrimeShellPath

open Finset

/-- Cover a set of targets with at most 4G times as many members as the
reserve. The fixed sieve handles the bulk and the reserve pays one unused
prime for each exception. -/
theorem realize_packet {A G : ℕ} (N : ℕ) {P Q T : Finset ℕ} (hA : 3 ≤ A)
    (hP : ∀ p ∈ P, p.Prime ∧ 3 ≤ p ∧ p < A)
    (hQ : ∀ q ∈ Q, q.Prime ∧ 3 ≤ q ∧ q < A)
    (hd : Disjoint P Q) (hT : ∀ t ∈ T, t.Prime ∧ A ≤ t)
    (hcover : 4 * G * (∏ p ∈ P, (p - 1)) ≤ ∏ p ∈ P, p)
    (hsize : T.card ≤ 4 * G * Q.card) :
    ∃ n : ℕ, N ≤ n ∧ 2 ∣ n ∧ ∀ t ∈ T, t + 2 ≤ n ∧ ¬t ∣ n ∧ pred n t < A := by
  have hp : ∀ p ∈ P, 0 < p := fun p h => (hP p h).1.pos
  obtain ⟨r, hr⟩ := packet_sieve P T hp
  let U := T.filter (fun t => ∀ p ∈ P, t % p ≠ r p % p)
  have hsmall : U.card ≤ Q.card := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < ∏ p ∈ P, p from prod_pos hp)
    calc
      _ ≤ T.card * (∏ p ∈ P, (p - 1)) := hr
      _ ≤ 4 * G * Q.card * (∏ p ∈ P, (p - 1)) := Nat.mul_le_mul_right _ hsize
      _ = Q.card * (4 * G * (∏ p ∈ P, (p - 1))) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ hcover
  refine packet_crt N (r := r) hA hP hQ hd hT ?_ hsmall
  intro t ht
  by_cases h : ∃ p ∈ P, t % p = r p % p
  · exact Or.inr h
  · exact Or.inl (mem_filter.mpr ⟨ht, fun p hp he => h ⟨p, hp, he⟩⟩)

/-- All the primes survive the divisibility test. Each has a real least
prime divisor below the *first* scale. No endpoint averaging occurs. -/
theorem simultaneous_prime_blocking (G : ℕ) :
    ∃ A₀ : ℕ, ∀ A ≥ A₀, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ G * A < n ∧ 2 ∣ n ∧
      ∀ t ∈ packetPrimes A G, ¬t ∣ n ∧ pred n t < A := by
  obtain ⟨P, hp, hprod⟩ := packet_density (4 * G)
  obtain ⟨A₀, hres⟩ := packet_reserve P
  refine ⟨A₀, ?_⟩
  intro A hA N
  obtain ⟨ha, hpA, Q, hQ, hd, hq⟩ := hres A hA
  have hP : ∀ p ∈ P, p.Prime ∧ 3 ≤ p ∧ p < A :=
    fun p h => ⟨(hp p h).1, (hp p h).2, hpA p h⟩
  have hT : ∀ t ∈ packetPrimes A G, t.Prime ∧ A ≤ t ∧ t < G * A := by
    intro t ht
    obtain ⟨hr, hlo, ht'⟩ := mem_filter.mp ht
    exact ⟨ht', hlo, mem_range.mp hr⟩
  have hsize : (packetPrimes A G).card ≤ 4 * G * Q.card := by
    calc
      _ ≤ 2 * G * (Nat.primesLE A).card := packet_count_upper ha hT
      _ ≤ 2 * G * (2 * Q.card) := Nat.mul_le_mul_left _ hq
      _ = _ := by ring
  have hT' : ∀ t ∈ packetPrimes A G, t.Prime ∧ A ≤ t :=
    fun t h => ⟨(hT t h).1, (hT t h).2.1⟩
  obtain ⟨n, hn, he, hblock⟩ := realize_packet (G := G) (N + G * A + 1)
    (by omega) hP hQ hd hT' hprod hsize
  exact ⟨n, by omega, by omega, he, fun t h => (hblock t h).2⟩

/-- The scales A, 2A, ..., 2^(k-1) A. -/
def dyadicScales (A k : ℕ) : Finset ℕ :=
  (range k).image fun i => 2 ^ i * A

/-- A common blocking condition forces every root outside the whole union.
Bertrand supplies a prime in each interval, even before taking the union. -/
theorem packet_all_outside {n A G : ℕ} {S : Finset ℕ} (hA : 3 ≤ A)
    (hn : G * A < n) (hS : ∀ B ∈ S, A ≤ B ∧ 2 * B ≤ G * A)
    (h : ∀ t ∈ packetPrimes A G, ¬t ∣ n ∧ pred n t < A) :
    (∀ B ∈ S, shell n B = (range (2 * B)).filter (fun t => B ≤ t ∧ t.Prime) ∧
      (shell n B).Nonempty ∧ targets n B = ∅) ∧
    outside n S = vertices n S ∧ cross n S = ∅ ∧ survivors n S = ∅ := by
  have hprime {B t : ℕ} (hB : B ∈ S) (hlo : B ≤ t) (hhi : t < 2 * B)
      (hp : t.Prime) : t ∈ packetPrimes A G := by
    obtain ⟨hab, hbg⟩ := hS B hB
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, hp⟩
  have hv {t : ℕ} (ht : t ∈ vertices n S) : t ∈ packetPrimes A G := by
    obtain ⟨B, hB, hs⟩ := mem_biUnion.mp ht
    obtain ⟨hlo, hhi, hp, _⟩ := shell_mem hs
    exact hprime hB hlo hhi hp
  have hnone {B : ℕ} (hB : B ∈ S) : targets n B = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro t ht
    obtain ⟨hs, hle, _⟩ := target_mem ht
    have hmem : t ∈ vertices n S := mem_biUnion.mpr ⟨B, hB, hs⟩
    exact (h t (hv hmem)).2.not_ge ((hS B hB).1.trans hle)
  have hr : roots n S = vertices n S := by
    apply Finset.ext
    intro t
    constructor
    · intro ht
      obtain ⟨B, hB, hs⟩ := mem_biUnion.mp ht
      exact mem_biUnion.mpr ⟨B, hB, (mem_sdiff.mp hs).1⟩
    · intro ht
      obtain ⟨B, hB, hs⟩ := mem_biUnion.mp ht
      exact mem_biUnion.mpr ⟨B, hB, mem_sdiff.mpr ⟨hs, by simp [hnone hB]⟩⟩
  have hb {t : ℕ} (ht : t ∈ vertices n S) : blocked n t := by
    obtain ⟨hi, hlo, _⟩ := mem_filter.mp (hv ht)
    have := mem_range.mp hi
    exact ⟨by omega, (h t (hv ht)).2.trans_le hlo⟩
  have hout {t : ℕ} (ht : t ∈ vertices n S) : pred n t ∉ vertices n S :=
    fun hm => (h t (hv ht)).2.not_ge (mem_filter.mp (hv hm)).2.1
  have he : external n S = vertices n S := by
    unfold external
    rw [hr]
    exact filter_true_of_mem fun _ ht => hb ht
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro B hB
    have hfull : shell n B = (range (2 * B)).filter (fun t => B ≤ t ∧ t.Prime) := by
      apply Finset.ext
      intro t
      simp only [shell, mem_filter, mem_range]
      exact ⟨fun ht => ⟨ht.1, ht.2.1, ht.2.2.1⟩,
        fun ht => ⟨ht.1, ht.2.1, ht.2.2, (h t (hprime hB ht.2.1 ht.1 ht.2.2)).1⟩⟩
    refine ⟨hfull, ?_, hnone hB⟩
    have := (hS B hB).1
    obtain ⟨p, hp, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (B - 1) (by omega)
    rw [hfull]
    exact ⟨p, mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, hp⟩⟩
  · unfold outside
    rw [he]
    exact filter_true_of_mem fun _ ht => hout ht
  · unfold cross
    rw [he]
    exact eq_empty_iff_forall_notMem.mpr fun _ ht =>
      hout (mem_filter.mp ht).1 (mem_filter.mp ht).2
  · unfold survivors
    rw [hr]
    exact eq_empty_iff_forall_notMem.mpr fun _ ht =>
      (mem_filter.mp ht).2 (hb (mem_filter.mp ht).1)

/-- For each finite k and all sufficiently large A, a single even endpoint
works on k consecutive, nonempty dyadic shells. Every prime is retained,
and all least blockers are below the bottom of the packet. -/
theorem simultaneous_dyadic_shells (k : ℕ) :
    ∃ A₀ : ℕ, ∀ A ≥ A₀, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 2 ^ k * A < n ∧ 2 ∣ n ∧
      (dyadicScales A k).card = k ∧
      (∀ t ∈ packetPrimes A (2 ^ k), ¬t ∣ n ∧ pred n t < A) ∧
      (∀ B ∈ dyadicScales A k,
        shell n B = (range (2 * B)).filter (fun t => B ≤ t ∧ t.Prime) ∧
        (shell n B).Nonempty ∧ targets n B = ∅) ∧
      outside n (dyadicScales A k) = vertices n (dyadicScales A k) ∧
      cross n (dyadicScales A k) = ∅ ∧ survivors n (dyadicScales A k) = ∅ := by
  obtain ⟨a, h⟩ := simultaneous_prime_blocking (2 ^ k)
  refine ⟨max a 3, ?_⟩
  intro A hA N
  obtain ⟨n, hN, hn, he, hb⟩ := h A (by omega) N
  have hS : ∀ B ∈ dyadicScales A k, A ≤ B ∧ 2 * B ≤ 2 ^ k * A := by
    intro B hB
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hB
    refine ⟨Nat.le_mul_of_pos_left A (pow_pos (by decide) _), ?_⟩
    rw [← Nat.mul_assoc, ← pow_succ']
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (mem_range.mp hi))
  have hcard : (dyadicScales A k).card = k := by
    unfold dyadicScales
    refine (card_image_iff.mpr ?_).trans (card_range k)
    intro i _ j _ hij
    change 2 ^ i * A = 2 ^ j * A at hij
    have hm : StrictMono (fun s : ℕ => (2 : ℕ) ^ s * A) := by
      intro s t hst
      exact Nat.mul_lt_mul_of_pos_right
        (Nat.pow_lt_pow_right (by decide : 1 < 2) hst) (by omega)
    exact hm.injective hij
  exact ⟨n, hN, hn, he, hcard, hb, packet_all_outside (by omega) hn hS hb⟩

-- Two full shells at a small shared endpoint, checked by kernel reduction.
example : 64 < (2606 : ℕ) ∧ 2 ∣ (2606 : ℕ) ∧
    ∀ t ∈ packetPrimes 16 4, ¬t ∣ 2606 ∧ pred 2606 t < 16 := by
  decide +kernel

end PrimeShellPath

#print axioms PrimeShellPath.realize_packet
#print axioms PrimeShellPath.simultaneous_prime_blocking
#print axioms PrimeShellPath.packet_all_outside
#print axioms PrimeShellPath.simultaneous_dyadic_shells
