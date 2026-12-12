import QuarterWeightWall
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.Fermat

set_option warningAsError true
open scoped BigOperators
namespace Erdos460.Acquisition.QuarterWeightWall

/-- The positive-owner tariff row of #135, in the actual anchored scan.
Quarter-roughness and strict endpoint membership are imposed separately. -/
def TariffRow (n d : ℕ) (S : ℕ → Prop) (b p : ℕ) : Prop :=
  0 < b ∧ S b ∧ Nat.Prime p ∧ p ∣ n-b ∧ d = b+2*p

def NearOnly (n d : ℕ) (S : ℕ → Prop) : Prop :=
  8 ≤ d ∧ rejectedQuarter n d ∧ ¬ S d ∧
  (∃ b p, TariffRow n d S b p ∧ 2*b < d) ∧
  ∀ b p, TariffRow n d S b p →
    Nat.log 2 p * d < Nat.log 2 n * b

noncomputable def nearOnlyWeight (n D : ℕ) (S : ℕ → Prop) : ℝ := by
  classical
  exact ∑ d ∈ (Finset.Icc 1 D).filter (fun d => NearOnly n d S), 1/(d:ℝ)

/-- Large binary height alone puts every positive-owner row of a fixed
prefix on the near side, irrespective of the actual number of owners. -/
theorem near_of_binary_height {n D d b p : ℕ} {S : ℕ → Prop}
    (hH : D^2 < Nat.log 2 n) (hd : d ≤ D)
    (hr : TariffRow n d S b p) :
    Nat.log 2 p * d < Nat.log 2 n * b := by
  obtain ⟨hb,_,_,_,he⟩ := hr
  have hp : p ≤ D := by omega
  calc
    Nat.log 2 p * d ≤ D*D :=
      Nat.mul_le_mul ((Nat.log_le_self 2 p).trans hp) hd
    _ < Nat.log 2 n := by simpa [pow_two] using hH
    _ ≤ Nat.log 2 n * b := by
      simpa using Nat.mul_le_mul_left (Nat.log 2 n) (show 1 ≤ b by omega)

/-- Pure powers of two realize the same odd-wheel pattern as #129.
No CRT lift introduces additional anchor primes. -/
theorem pow2_oddWheel_exists (D N : ℕ) :
    ∃ E : ℕ, D^2 < E ∧ N ≤ 2^E ∧ D^2 < 2^E ∧
      OddWheel (2^E) D := by
  let E := D.factorial * (D^2+N+D+1)
  have hE : D^2+N+D+1 ≤ E := by
    dsimp [E]
    simpa only [one_mul] using Nat.mul_le_mul_right (D^2+N+D+1)
      (show 1 ≤ D.factorial from Nat.factorial_pos D)
  have hpow : E < 2^E := Nat.lt_two_pow_self
  have hEpos : E ≠ 0 := by omega
  refine ⟨E,by omega,by omega,by omega,by omega,?_,?_⟩
  · exact dvd_pow_self 2 hEpos
  · intro p hp hp2 hpD
    have hcop : Nat.Coprime 2 p :=
      (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hp2)
    have hfermat := Nat.ModEq.pow_totient hcop
    rw [Nat.totient_prime hp] at hfermat
    obtain ⟨k,hk⟩ := Nat.dvd_factorial
      (show 0 < p-1 by have := hp.two_le; omega)
      (show p-1 ≤ D by omega)
    have he : E = (p-1)*(k*(D^2+N+D+1)) := by
      dsimp [E]
      rw [hk,Nat.mul_assoc]
    have hmod : 2^E ≡ 1 [MOD p] := by
      rw [he,pow_mul]
      simpa using hfermat.pow (k*(D^2+N+D+1))
    exact (Nat.modEq_iff_dvd' (show 1 ≤ 2^E by omega)).mp hmod.symm

theorem pow2_anchor_prime {E p : ℕ} (hp : Nat.Prime p)
    (hd : p ∣ 2^E) : p = 2 :=
  (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
    (hp.dvd_of_dvd_pow hd)

/-- Every odd-prime row in the required range has a positive
quarter-rough witness at owner one; all its tariff witnesses are near. -/
theorem prime_row_near_only {n D p : ℕ} {S : ℕ → Prop}
    (hw : OddWheel n D) (hg : Greedy n S)
    (hH : D^2 < Nat.log 2 n) (hp : Nat.Prime p)
    (hp5 : 5 ≤ p) (hd : 1+2*p ≤ D) :
    NearOnly n (1+2*p) S := by
  have hrow := rejected_prime_row hw hg hp (by omega) hd
  refine ⟨by omega,hrow.1,hrow.2,?_,?_⟩
  · refine ⟨1,p,⟨by omega,selected_one hg (by have := hw.1; omega),
      hp,hw.2.2 p hp (by omega) (by omega),rfl⟩,by omega⟩
  · intro b q hr
    exact near_of_binary_height hH hd hr

/-- Prime labels beyond 3 still supply arbitrarily large reciprocal
mass. This also keeps all targets in the #135 range d≥8. -/
theorem prime_tail_five_unbounded (C : ℝ) :
    ∃ K : ℕ, C < ∑ p ∈ (Finset.Icc 5 K).filter Nat.Prime, 1/(p:ℝ) := by
  obtain ⟨K,hK⟩ := oddPrimeTail_unbounded (C+1)
  classical
  let P := (Finset.Icc 5 K).filter Nat.Prime
  have hsub : (Finset.Icc 3 K).filter Nat.Prime ⊆ insert 3 P := by
    intro p hp
    obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hp
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hi
    by_cases he : p=3
    · simp [he]
    · have h4 : p ≠ 4 := by
        intro h
        subst p
        exact (by decide : ¬ Nat.Prime 4) hp
      exact Finset.mem_insert_of_mem
        (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,hhi⟩,hp⟩)
  have hnot : 3 ∉ P := by simp [P]
  have hle := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun p : ℕ => (1:ℝ)/p) hsub (by intros; positivity)
  rw [Finset.sum_insert hnot] at hle
  unfold oddPrimeTail at hK
  refine ⟨K,?_⟩
  change C < ∑ p ∈ P, 1/(p:ℝ)
  linarith

theorem near_only_lower {n D K : ℕ} {S : ℕ → Prop}
    (hw : OddWheel n D) (hg : Greedy n S)
    (hH : D^2 < Nat.log 2 n) (hK : 1+2*K ≤ D) :
    (∑ p ∈ (Finset.Icc 5 K).filter Nat.Prime, 1/(p:ℝ))/3 ≤
      nearOnlyWeight n D S := by
  classical
  let P := (Finset.Icc 5 K).filter Nat.Prime
  let R := P.image (fun p => 1+2*p)
  have hsub : R ⊆ (Finset.Icc 1 D).filter (fun d => NearOnly n d S) := by
    intro d hd
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hi,hprime⟩ := Finset.mem_filter.mp hp
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,
      prime_row_near_only hw hg hH hprime hlo (by omega)⟩
  unfold nearOnlyWeight
  calc
    _ = ∑ p ∈ P, (1/(p:ℝ))/3 := by rw [Finset.sum_div]
    _ ≤ ∑ p ∈ P, 1/((1+2*p:ℕ):ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      have hp5 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
      have hpR : (0:ℝ)<p := by exact_mod_cast (show 0<p by omega)
      have hp1 : (1:ℝ)≤p := by exact_mod_cast (show 1≤p by omega)
      push_cast
      rw [show 1/(p:ℝ)/3 = 1/(3*p) by ring]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    _ = ∑ d ∈ R, 1/(d:ℝ) := by
      unfold R
      rw [Finset.sum_image]
      intro a _ b _ he
      dsimp at he
      omega
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)

/-- Falsifier for a height-insensitive near-only rejection transfer,
even with no anchor prime exceeding 2. This concerns a common finite
prefix, not the full strict weight. -/
theorem pow2_near_only_unbounded (C : ℝ) (N : ℕ) :
    ∃ E D : ℕ, N ≤ 2^E ∧ D^2 < E ∧ D^2 < 2^E ∧
      (∀ p, Nat.Prime p → p ∣ 2^E → p = 2) ∧
      ∀ S : ℕ → Prop, Greedy (2^E) S →
        prefixWeight S D ≤ 2 ∧ C < nearOnlyWeight (2^E) D S := by
  obtain ⟨K,hK⟩ := prime_tail_five_unbounded (3*C)
  let D := 1+2*K
  obtain ⟨E,hE,hN,hD,hw⟩ := pow2_oddWheel_exists D N
  have hH : D^2 < Nat.log 2 (2^E) := by
    rwa [Nat.log_pow (by decide : 1<2)]
  refine ⟨E,D,hN,hE,hD,fun p hp hd => pow2_anchor_prime hp hd,?_⟩
  intro S hg
  refine ⟨shifted_wheel_prefix_bound hw hg,?_⟩
  have hl := near_only_lower hw hg hH (le_refl (1+2*K))
  linarith

#print axioms near_of_binary_height
#print axioms pow2_oddWheel_exists
#print axioms pow2_anchor_prime
#print axioms prime_row_near_only
#print axioms prime_tail_five_unbounded
#print axioms near_only_lower
#print axioms pow2_near_only_unbounded

end Erdos460.Acquisition.QuarterWeightWall
