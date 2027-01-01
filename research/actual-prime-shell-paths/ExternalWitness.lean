import PrimeShellPath

/-!
# A full prime shell can consist entirely of external roots

For A ≥ 18 choose the first c ≡ 4 (mod 30) at or above A.
Then A ≤ c < 2A and c−1, c, c+1 are composite. At a large endpoint
congruent to c modulo (2A+c)!, the actual least divisor for a prime
p in [A,2A) is the least divisor of |p−c|. This distance is in [2,A),
so no prime is lost and no predecessor lies inside the shell. Six small
profiles extend the result to all A ≥ 6. The threshold is sharp.

The endpoint depends on the scale. This obstruction says nothing about
simultaneous supply across an unbounded number of shells at one endpoint.
-/

namespace PrimeShellPath

open Finset

/-- A short divisor sees the distance to the center, on either side. -/
theorem centered_dvd_iff {n c p q : ℕ} (hc : c ≤ n) (hp : p ≤ n)
    (hq : q ∣ n - c) : q ∣ n - p ↔ q ∣ (p - c) + (c - p) := by
  rcases le_total p c with h | h
  · have he : n - p = (n - c) + ((p - c) + (c - p)) := by omega
    rw [he]
    exact (Nat.dvd_add_iff_right hq).symm
  · have he : n - c = (n - p) + ((p - c) + (c - p)) := by omega
    rw [he] at hq
    exact ⟨fun hd => (Nat.dvd_add_iff_right hd).mpr hq,
      fun hd => (Nat.dvd_add_iff_left hd).mpr hq⟩

/-- The whole least-divisor map is determined by a centered residue profile.
In particular we need only the primes through the distance, not a factorial. -/
theorem pred_eq_center_distance {n c p : ℕ} (hc : c ≤ n) (hp : p + 2 ≤ n)
    (hd : 2 ≤ (p - c) + (c - p))
    (hprofile : ∀ q : ℕ, q.Prime → q ≤ (p - c) + (c - p) → q ∣ n - c) :
    pred n p = ((p - c) + (c - p)).minFac := by
  let d := (p - c) + (c - p)
  have hdp : d.minFac.Prime := Nat.minFac_prime (by unfold d; omega)
  have hdl : d.minFac ≤ d := Nat.minFac_le (by unfold d; omega)
  have hle : pred n p ≤ d.minFac :=
    Nat.minFac_le_of_dvd hdp.two_le
      ((centered_dvd_iff hc (by omega : p ≤ n) (hprofile _ hdp hdl)).mpr (Nat.minFac_dvd d))
  have hpp : (pred n p).Prime := Nat.minFac_prime (by omega : n - p ≠ 1)
  exact le_antisymm hle (Nat.minFac_le_of_dvd hpp.two_le
    ((centered_dvd_iff hc (by omega : p ≤ n) (hprofile _ hpp (hle.trans hdl))).mp
      (Nat.minFac_dvd (n - p))))

/-- Starting at scale 18, the first integer congruent to four modulo thirty
at or above A works. For smaller shells use six finite profiles. -/
def shellCenter (A : ℕ) : ℕ :=
  if A ≤ 7 then 16 else if A = 8 then 18 else if A = 9 then 20 else
  if A ≤ 11 then 172 else if A ≤ 13 then 28 else if A ≤ 17 then 26 else
  30 * ((A + 25) / 30) + 4

private theorem small_centers :
    ∀ A ∈ range 18, 6 ≤ A →
      2 ∣ shellCenter A ∧ ∀ p ∈ range (2 * A), A ≤ p → p.Prime →
        2 ≤ (p - shellCenter A) + (shellCenter A - p) ∧
        ¬ p ∣ (p - shellCenter A) + (shellCenter A - p) ∧
        ((p - shellCenter A) + (shellCenter A - p)).minFac < A := by
  decide +kernel

/-- Each shell prime is separated from the center and its two neighbors,
does not divide the distance, and the distance has a divisor below A. -/
theorem shellCenter_profile {A : ℕ} (hA : 6 ≤ A) :
    2 ∣ shellCenter A ∧ ∀ p ∈ range (2 * A), A ≤ p → p.Prime →
      2 ≤ (p - shellCenter A) + (shellCenter A - p) ∧
      ¬ p ∣ (p - shellCenter A) + (shellCenter A - p) ∧
      ((p - shellCenter A) + (shellCenter A - p)).minFac < A := by
  by_cases hsmall : A < 18
  · exact small_centers A (mem_range.mpr hsmall) hA
  have he : shellCenter A = 30 * ((A + 25) / 30) + 4 := by
    unfold shellCenter
    split_ifs <;> omega
  refine ⟨by rw [he]; omega, ?_⟩
  intro p hpa hap hp
  have hlt := mem_range.mp hpa
  have h2 : ¬ 2 ∣ p := fun h => by
    have := (Nat.prime_def_lt.mp hp).2 2 (by omega) h
    omega
  have h3 : ¬ 3 ∣ p := fun h => by
    have := (Nat.prime_def_lt.mp hp).2 3 (by omega) h
    omega
  have h5 : ¬ 5 ∣ p := fun h => by
    have := (Nat.prime_def_lt.mp hp).2 5 (by omega) h
    omega
  have hc : shellCenter A < 2 * A := by
    by_cases h : A < 30
    · have : (A + 25) / 30 = 1 := by omega
      omega
    · omega
  have hl : p ≠ shellCenter A - 1 := fun h => h3 ⟨10 * ((A + 25) / 30) + 1, by omega⟩
  have hr : p ≠ shellCenter A + 1 := fun h => h5 ⟨6 * ((A + 25) / 30) + 1, by omega⟩
  have hd : 2 ≤ (p - shellCenter A) + (shellCenter A - p) := by omega
  have hdu : (p - shellCenter A) + (shellCenter A - p) < A := by omega
  refine ⟨hd, fun h => ?_, (Nat.minFac_le (by omega)).trans_lt hdu⟩
  have := Nat.le_of_dvd (by omega) h
  omega

/-- Every prime in the interval is retained. All are roots with a genuine
least-prime predecessor below the shell. The endpoint can be arbitrarily
large and even, for every prescribed scale A ≥ 6. -/
theorem full_external_shell (A N : ℕ) (hA : 6 ≤ A) :
    ∃ n : ℕ, N ≤ n ∧ 2 * A + 1 ≤ n ∧ 2 ∣ n ∧
      shell n A = (range (2 * A)).filter (fun p => A ≤ p ∧ p.Prime) ∧
      (∀ p ∈ shell n A,
        pred n p = ((p - shellCenter A) + (shellCenter A - p)).minFac ∧ pred n p < A) ∧
      targets n A = ∅ := by
  let c := shellCenter A
  let M := (N + 2 * A + 1) * (2 * A + c).factorial
  let n := M + c
  have hM : N + 2 * A + 1 ≤ M := Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
  have hn : 2 * A + 1 ≤ n := by unfold n; omega
  have hc : c ≤ n := by unfold n; omega
  have hprof : ∀ q : ℕ, q.Prime → q ≤ 2 * A + c → q ∣ n - c := by
    intro q hq hle
    rw [show n - c = M by unfold n; omega]
    exact (Nat.dvd_factorial hq.pos hle).trans (Nat.dvd_mul_left _ _)
  obtain ⟨hce, hdist⟩ := shellCenter_profile hA
  have heven : 2 ∣ n := by
    have := hprof 2 Nat.prime_two (by omega)
    omega
  have hpred : ∀ p ∈ shell n A,
      pred n p = ((p - c) + (c - p)).minFac ∧ pred n p < A := by
    intro p h
    obtain ⟨hap, hpa, hp, _⟩ := shell_mem h
    obtain ⟨hd, _, hlt⟩ := hdist p (mem_range.mpr hpa) hap hp
    have he := pred_eq_center_distance hc (by omega : p + 2 ≤ n) hd
      (fun q hq hle => hprof q hq (by omega))
    exact ⟨he, he.trans_lt hlt⟩
  refine ⟨n, by unfold n; omega, hn, heven, ?_, hpred, ?_⟩
  · ext p
    simp only [shell, mem_filter, mem_range]
    refine ⟨fun h => ⟨h.1, h.2.1, h.2.2.1⟩, ?_⟩
    rintro ⟨hpa, hap, hp⟩
    refine ⟨hpa, hap, hp, fun hd => ?_⟩
    exact (hdist p (mem_range.mpr hpa) hap hp).2.1
      ((centered_dvd_iff hc (by omega : p ≤ n) (hprof p hp (by omega))).mp
        (Nat.dvd_sub hd (dvd_refl p)))
  · apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hs, hle, _⟩ := target_mem hp
    exact (hpred p hs).2.not_ge hle

/-- Sharpness for every smaller scale in the prime-shell model. At an even
endpoint every external least prime below five must be three. This cannot
hold for both five and seven, and three is not external at scale three. -/
theorem full_external_shell_impossible {A n : ℕ} (hA : 3 ≤ A) (hsmall : A ≤ 5)
    (hn : 2 * A + 1 ≤ n) (heven : 2 ∣ n)
    (hs : shell n A = (range (2 * A)).filter (fun p => A ≤ p ∧ p.Prime))
    (he : ∀ p ∈ shell n A, pred n p < A) : False := by
  have h3 : ∀ p ∈ shell n A, pred n p = 3 := by
    intro p h
    obtain ⟨hap, hpa, hp, _⟩ := shell_mem h
    have hlow := (Nat.minFac_prime (by omega : n - p ≠ 1)).two_le
    have hne : (n - p).minFac ≠ 2 := by
      rw [Ne, Nat.minFac_eq_two_iff]
      have := hp.mod_two_eq_one_iff_ne_two.mpr (by omega)
      omega
    have hne' : (n - p).minFac ≠ 4 := fun hh =>
      (by decide : ¬ Nat.Prime 4) (hh ▸ Nat.minFac_prime (by omega : n - p ≠ 1))
    have hlt := he p h
    unfold pred at hlt ⊢
    omega
  have h5 : 5 ∈ shell n A := by
    rw [hs]
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), hsmall, by decide⟩
  have ha := he 5 h5
  rw [h3 5 h5] at ha
  have h7 : 7 ∈ shell n A := by
    rw [hs]
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, by decide⟩
  have hdiv : ∀ p ∈ shell n A, 3 ∣ n - p := fun p h => by
    rw [← h3 p h]
    exact Nat.minFac_dvd _
  have := hdiv 5 h5
  have := hdiv 7 h7
  omega

/-- Both actual roots have gap eight throughout the progression. At k = 0
the odd predecessors exhaust the parity-stripped factor (38−8)/2. -/
theorem two_external_roots (k : ℕ) :
    let n := 38 + 4290 * k
    shell n 8 = {11, 13} ∧ pred n 11 = 3 ∧ pred n 13 = 5 ∧
      targets n 8 = ∅ ∧ 11 - pred n 11 = 8 ∧ 13 - pred n 13 = 8 := by
  intro n
  have hn : 15 ≤ n := by unfold n; omega
  have hprof : ∀ q : ℕ, q.Prime → q ≤ 5 → q ∣ n - 8 := by
    intro q hq hle
    have hne : q ≠ 4 := fun he => (by decide : ¬ Nat.Prime 4) (he ▸ hq)
    have hlo := hq.two_le
    have : q = 2 ∨ q = 3 ∨ q = 5 := by omega
    rcases this with rfl | rfl | rfl <;> unfold n <;> omega
  have h11 : pred n 11 = 3 := by
    rw [pred_eq_center_distance (by omega : 8 ≤ n) (by omega : 11 + 2 ≤ n)
      (by decide) (fun q hq hle => hprof q hq (by omega))]
    decide +kernel
  have h13 : pred n 13 = 5 := by
    rw [pred_eq_center_distance (by omega : 8 ≤ n) (by omega : 13 + 2 ≤ n)
      (by decide) hprof]
    decide +kernel
  have hs : shell n 8 = {11, 13} := by
    have ht : (range (2 * 8)).filter (fun p => 8 ≤ p ∧ p.Prime) = {11, 13} := by
      decide +kernel
    ext p
    rw [← ht]
    simp only [shell, mem_filter, mem_range]
    refine ⟨fun h => ⟨h.1, h.2.1, h.2.2.1⟩, ?_⟩
    rintro ⟨hlt, hlo, hp⟩
    refine ⟨hlt, hlo, hp, ?_⟩
    have hm : p ∈ (range (2 * 8)).filter (fun p => 8 ≤ p ∧ p.Prime) :=
      mem_filter.mpr ⟨mem_range.mpr hlt, hlo, hp⟩
    rw [ht] at hm
    simp only [mem_insert, mem_singleton] at hm
    rcases hm with rfl | rfl <;> unfold n <;> omega
  refine ⟨hs, h11, h13, ?_, by omega, by omega⟩
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨hm, hle, _⟩ := target_mem hp
  rw [hs] at hm
  simp only [mem_insert, mem_singleton] at hm
  rcases hm with rfl | rfl <;> omega

end PrimeShellPath

#print axioms PrimeShellPath.centered_dvd_iff
#print axioms PrimeShellPath.pred_eq_center_distance
#print axioms PrimeShellPath.shellCenter_profile
#print axioms PrimeShellPath.full_external_shell
#print axioms PrimeShellPath.full_external_shell_impossible
#print axioms PrimeShellPath.two_external_roots
