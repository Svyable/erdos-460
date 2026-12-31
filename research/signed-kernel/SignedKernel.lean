import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

noncomputable section

namespace Erdos460.SignedKernel

/-- Sum over the positive integers 1, ..., N. -/
def positiveSum (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => positiveSum f n + f (n + 1)

@[simp] theorem positiveSum_zero (f : ℕ → ℝ) : positiveSum f 0 = 0 := rfl
@[simp] theorem positiveSum_succ (f : ℕ → ℝ) (n : ℕ) :
    positiveSum f (n + 1) = positiveSum f n + f (n + 1) := rfl

theorem positiveSum_add (f g : ℕ → ℝ) (N : ℕ) :
    positiveSum (fun h => f h + g h) N = positiveSum f N + positiveSum g N := by
  induction N with
  | zero => simp
  | succ n ih => simp only [positiveSum_succ, ih]; ring

theorem positiveSum_sub (f g : ℕ → ℝ) (N : ℕ) :
    positiveSum (fun h => f h - g h) N = positiveSum f N - positiveSum g N := by
  induction N with
  | zero => simp
  | succ n ih => simp only [positiveSum_succ, ih]; ring

theorem positiveSum_mul_const (f : ℕ → ℝ) (c : ℝ) (N : ℕ) :
    positiveSum (fun h => f h * c) N = positiveSum f N * c := by
  induction N with
  | zero => simp
  | succ n ih => simp only [positiveSum_succ, ih]; ring

theorem positiveSum_const (c : ℝ) (N : ℕ) :
    positiveSum (fun _ => c) N = (N : ℝ) * c := by
  induction N with
  | zero => simp
  | succ n ih => simp only [positiveSum_succ, ih, Nat.cast_add, Nat.cast_one]; ring

theorem positiveSum_congr {f g : ℕ → ℝ} (N : ℕ)
    (h : ∀ i, 0 < i → i ≤ N → f i = g i) : positiveSum f N = positiveSum g N := by
  induction N with
  | zero => rfl
  | succ n ih =>
    rw [positiveSum_succ, positiveSum_succ, ih (fun i hi hin => h i hi (by omega)),
      h (n + 1) (by omega) (by omega)]

theorem positiveSum_mono {f g : ℕ → ℝ} (N : ℕ)
    (h : ∀ i, 0 < i → i ≤ N → f i ≤ g i) : positiveSum f N ≤ positiveSum g N := by
  induction N with
  | zero => exact le_refl 0
  | succ n ih =>
    exact add_le_add (ih (fun i hi hin => h i hi (by omega))) (h (n + 1) (by omega) (by omega))

/-- Exact finite Abel consequence, requiring only signed prefix bounds. -/
theorem weighted_positiveSum_nonpos (f w : ℕ → ℝ) (N : ℕ)
    (hp : ∀ k, k ≤ N → positiveSum f k ≤ 0)
    (hw : ∀ i, 0 < i → i ≤ N → 0 ≤ w i)
    (ha : ∀ i j, 0 < i → i ≤ j → j ≤ N → w j ≤ w i) :
    positiveSum (fun i => f i * w i) N ≤ 0 := by
  induction N generalizing w with
  | zero => exact le_refl 0
  | succ n ih =>
    have hprefix : ∀ k, k ≤ n → positiveSum f k ≤ 0 :=
      fun k hk => hp k (by omega)
    have hnonneg : ∀ i, 0 < i → i ≤ n → 0 ≤ w i - w (n + 1) := by
      intro i hi hin
      exact sub_nonneg.mpr (ha i (n + 1) hi (by omega) (by omega))
    have hanti : ∀ i j, 0 < i → i ≤ j → j ≤ n →
        w j - w (n + 1) ≤ w i - w (n + 1) := by
      intro i j hi hij hjn
      exact sub_le_sub_right (ha i j hi hij (by omega)) _
    have hsmall := ih (fun i => w i - w (n + 1)) hprefix hnonneg hanti
    have hlast := mul_nonpos_of_nonpos_of_nonneg (hp (n + 1) (le_refl _))
      (hw (n + 1) (by omega) (by omega))
    have heq : positiveSum (fun i => f i * (w i - w (n + 1))) n =
        positiveSum (fun i => f i * w i) n - positiveSum f n * w (n + 1) := by
      calc
        _ = positiveSum (fun i => f i * w i - f i * w (n + 1)) n := by
          apply positiveSum_congr; intros; ring
        _ = _ := by rw [positiveSum_sub, positiveSum_mul_const]
    rw [heq] at hsmall
    simp only [positiveSum_succ] at hlast ⊢
    nlinarith

/-- Counting positive multiples has no endpoint loss, even at modulus zero. -/
theorem positiveSum_dvd_indicator (d H : ℕ) :
    positiveSum (fun h => if d ∣ h then (1 : ℝ) else 0) H = (H / d : ℕ) := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [positiveSum_succ, ih, Nat.succ_div]
    split_ifs <;> simp

/-- A finite nonnegative divisor expansion; repeated moduli are permitted. -/
def divisorKernel : List (ℕ × ℝ) → ℕ → ℝ
  | [], _ => 0
  | (d, c) :: D, h => (if d ∣ h then c else 0) + divisorKernel D h

/-- Exact complete-period mean when the moduli are positive. -/
def divisorDensity : List (ℕ × ℝ) → ℝ
  | [] => 0
  | (d, c) :: D => c / (d : ℝ) + divisorDensity D

def divisorFloorSum : List (ℕ × ℝ) → ℕ → ℝ
  | [], _ => 0
  | (d, c) :: D, H => (H / d : ℕ) * c + divisorFloorSum D H

/-- Positivity is local to the actual atoms; zero moduli are excluded. -/
def Admissible (D : List (ℕ × ℝ)) : Prop :=
  ∀ z ∈ D, 0 < z.1 ∧ 0 ≤ z.2

theorem positiveSum_divisorKernel (D : List (ℕ × ℝ)) (H : ℕ) :
    positiveSum (divisorKernel D) H = divisorFloorSum D H := by
  induction D with
  | nil => simp [divisorKernel, divisorFloorSum, positiveSum_const]
  | cons z D ih =>
    rcases z with ⟨d, c⟩
    change positiveSum (fun h => (if d ∣ h then c else 0) + divisorKernel D h) H = _
    rw [positiveSum_add, ih]
    have hx : positiveSum (fun h => if d ∣ h then c else 0) H = (H / d : ℕ) * c := by
      calc
        _ = positiveSum (fun h => (if d ∣ h then (1 : ℝ) else 0) * c) H := by
          apply positiveSum_congr
          intro h _ _
          split_ifs <;> simp
        _ = _ := by rw [positiveSum_mul_const, positiveSum_dvd_indicator]
    rw [hx]
    rfl

theorem cast_nat_div_le (H d : ℕ) (hd : 0 < d) :
    ((H / d : ℕ) : ℝ) ≤ (H : ℝ) / (d : ℝ) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  apply (le_div_iff₀ hdR).mpr
  exact_mod_cast Nat.div_mul_le_self H d

theorem divisorFloorSum_le (D : List (ℕ × ℝ)) (H : ℕ) (hD : Admissible D) :
    divisorFloorSum D H ≤ (H : ℝ) * divisorDensity D := by
  induction D with
  | nil => simp [divisorFloorSum, divisorDensity]
  | cons z D ih =>
    rcases z with ⟨d, c⟩
    have hz : 0 < d ∧ 0 ≤ c := hD (d, c) (by simp)
    have htail : Admissible D := by
      intro z hz
      exact hD z (by simp [hz])
    have hterm := mul_le_mul_of_nonneg_right (cast_nat_div_le H d hz.1) hz.2
    have hrest := ih htail
    simp only [divisorFloorSum, divisorDensity]
    calc
      _ ≤ ((H : ℝ) / (d : ℝ)) * c + (H : ℝ) * divisorDensity D :=
        add_le_add hterm hrest
      _ = _ := by ring

/-- Signed prefix cancellation follows from positive coefficients and mean at most one.
This retains the sign discarded by an absolute-value singular-series estimate. -/
theorem divisor_prefix_nonpos (D : List (ℕ × ℝ)) (H : ℕ)
    (hD : Admissible D) (hmean : divisorDensity D ≤ 1) :
    positiveSum (fun h => divisorKernel D h - 1) H ≤ 0 := by
  rw [positiveSum_sub, positiveSum_divisorKernel, positiveSum_const]
  have hfloor := divisorFloorSum_le D H hD
  have hscale := mul_le_mul_of_nonneg_left hmean (show (0 : ℝ) ≤ H by positivity)
  nlinarith

/-- The finite monotone-weight covariance row, with no distributional hypotheses. -/
theorem weighted_divisor_prefix_nonpos (D : List (ℕ × ℝ)) (w : ℕ → ℝ) (H : ℕ)
    (hD : Admissible D) (hmean : divisorDensity D ≤ 1)
    (hw : ∀ i, 0 < i → i ≤ H → 0 ≤ w i)
    (ha : ∀ i j, 0 < i → i ≤ j → j ≤ H → w j ≤ w i) :
    positiveSum (fun h => (divisorKernel D h - 1) * w h) H ≤ 0 := by
  exact weighted_positiveSum_nonpos _ w H
    (fun k _ => divisor_prefix_nonpos D k hD hmean) hw ha

/-- Adjoin one local factor u + v * 1_{p ∣ h} to a divisor expansion. -/
def extendAtoms (p : ℕ) (u v : ℝ) : List (ℕ × ℝ) → List (ℕ × ℝ)
  | [] => []
  | (d, c) :: D => (d, u * c) :: (p * d, v * c) :: extendAtoms p u v D

/-- This is the sole coprimality input needed to multiply local kernels. -/
theorem coprime_product_dvd (p d h : ℕ) (hpd : p.Coprime d) :
    p * d ∣ h ↔ p ∣ h ∧ d ∣ h := by
  constructor
  · intro hmul
    exact ⟨dvd_trans (dvd_mul_right p d) hmul, dvd_trans (dvd_mul_left d p) hmul⟩
  · intro hh
    exact hpd.mul_dvd_of_dvd_of_dvd hh.1 hh.2

theorem divisorKernel_extendAtoms (D : List (ℕ × ℝ)) (p h : ℕ) (u v : ℝ)
    (hc : ∀ z ∈ D, p.Coprime z.1) :
    divisorKernel (extendAtoms p u v D) h =
      (u + if p ∣ h then v else 0) * divisorKernel D h := by
  induction D with
  | nil => simp [extendAtoms, divisorKernel]
  | cons z D ih =>
    rcases z with ⟨d, c⟩
    have hpd := hc (d, c) (by simp)
    have htail : ∀ z ∈ D, p.Coprime z.1 := by
      intro z hz
      exact hc z (by simp [hz])
    simp only [extendAtoms, divisorKernel, ih htail, coprime_product_dvd p d h hpd]
    by_cases hp : p ∣ h <;> by_cases hd : d ∣ h <;> simp [hp, hd] <;> ring

theorem divisorDensity_extendAtoms (D : List (ℕ × ℝ)) (p : ℕ) (u v : ℝ) :
    divisorDensity (extendAtoms p u v D) = (u + v / (p : ℝ)) * divisorDensity D := by
  induction D with
  | nil => simp [extendAtoms, divisorDensity]
  | cons z D ih =>
    rcases z with ⟨d, c⟩
    simp only [extendAtoms, divisorDensity, ih, Nat.cast_mul, div_eq_mul_inv, mul_inv_rev]
    ring

theorem admissible_extendAtoms (D : List (ℕ × ℝ)) (p : ℕ) (u v : ℝ)
    (hD : Admissible D) (hp : 0 < p) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Admissible (extendAtoms p u v D) := by
  induction D with
  | nil => simp [Admissible, extendAtoms]
  | cons z D ih =>
    rcases z with ⟨d, c⟩
    have hz : 0 < d ∧ 0 ≤ c := hD (d, c) (by simp)
    have ht : Admissible D := by
      intro z hz
      exact hD z (by simp [hz])
    intro z hz'
    simp only [extendAtoms, List.mem_cons] at hz'
    rcases hz' with rfl | rfl | htail
    · exact ⟨hz.1, mul_nonneg hu hz.2⟩
    · exact ⟨Nat.mul_pos hp hz.1, mul_nonneg hv hz.2⟩
    · exact ih ht z htail

/-- The exact normalization of one genuine sieve-correlation local factor. -/
theorem local_correlation_normalization (p : ℝ) (hp : 2 ≤ p) :
    (1 - 1 / (p - 1)^2) + (p / (p - 1)^2) / p = 1 := by
  have hp0 : p ≠ 0 := by linarith
  have hid : (p / (p - 1)^2) / p = (p / p) * (1 / (p - 1)^2) := by ring
  rw [hid, div_self hp0]
  ring

theorem local_correlation_coefficients_nonneg (p : ℝ) (hp : 2 ≤ p) :
    0 ≤ 1 - 1 / (p - 1)^2 ∧ 0 ≤ p / (p - 1)^2 := by
  have hsq : 1 ≤ (p - 1)^2 := by nlinarith
  have hi : 1 / (p - 1)^2 ≤ 1 := by
    exact (div_le_one (by nlinarith : 0 < (p - 1)^2)).mpr hsq
  constructor
  · linarith
  · exact div_nonneg (by linarith) (sq_nonneg _)

/-- A finite arithmetic kernel with certified positive expansion and mean one. -/
structure CorrelationData where
  atoms : List (ℕ × ℝ)
  admissible : Admissible atoms
  normalized : divisorDensity atoms = 1

/-- The empty product of local correlation factors. -/
def unitCorrelationData : CorrelationData where
  atoms := [(1, 1)]
  admissible := by simp [Admissible]
  normalized := by norm_num [divisorDensity]

/-- Adjoining a fresh modulus preserves the certificate. The exact product
interpretation additionally uses coprimality, in correlationData_step_kernel. -/
def correlationDataStep (D : CorrelationData) (p : ℕ) (hp : 2 ≤ p) : CorrelationData where
  atoms := extendAtoms p (1 - 1 / ((p : ℝ) - 1)^2) ((p : ℝ) / ((p : ℝ) - 1)^2) D.atoms
  admissible := by
    have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
    obtain ⟨hu, hv⟩ := local_correlation_coefficients_nonneg (p : ℝ) hpR
    exact admissible_extendAtoms _ p _ _ D.admissible (by omega) hu hv
  normalized := by
    rw [divisorDensity_extendAtoms, D.normalized]
    have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
    rw [local_correlation_normalization _ hpR, one_mul]

/-- This identifies the certified expansion with the next actual local factor.
The coprimality assumption is arithmetic and cannot be dropped. -/
theorem correlationData_step_kernel (D : CorrelationData) (p h : ℕ) (hp : 2 ≤ p)
    (hc : ∀ z ∈ D.atoms, p.Coprime z.1) :
    divisorKernel (correlationDataStep D p hp).atoms h =
      ((1 - 1 / ((p : ℝ) - 1)^2) +
        if p ∣ h then (p : ℝ) / ((p : ℝ) - 1)^2 else 0) * divisorKernel D.atoms h := by
  exact divisorKernel_extendAtoms D.atoms p h _ _ hc

/-- The exact weighted signed inequality for any constructed arithmetic kernel. -/
theorem correlationData_weighted_nonpos (D : CorrelationData) (w : ℕ → ℝ) (H : ℕ)
    (hw : ∀ i, 0 < i → i ≤ H → 0 ≤ w i)
    (ha : ∀ i j, 0 < i → i ≤ j → j ≤ H → w j ≤ w i) :
    positiveSum (fun h => (divisorKernel D.atoms h - 1) * w h) H ≤ 0 :=
  weighted_divisor_prefix_nonpos D.atoms w H D.admissible (le_of_eq D.normalized) hw ha

/-- Empty supports and zero-length blocks are included in the theorem. -/
theorem empty_kernel_discrepancy (H : ℕ) :
    positiveSum (fun h => divisorKernel [] h - 1) H = -(H : ℝ) := by
  simpa [divisorKernel] using positiveSum_const (-1) H

/-- A concrete normalized kernel: the parity correlation factor. -/
theorem parity_kernel_mean : divisorDensity [(2, 2)] = 1 := by
  norm_num [divisorDensity]

/-- A concrete falsifier to dropping monotonicity of the weights. -/
theorem nonmonotone_weight_falsifier :
    positiveSum
      (fun h => (divisorKernel [(2, 2)] h - 1) * (if h = 2 then 1 else 0)) 2 = 1 := by
  norm_num [positiveSum, divisorKernel]

/-- Even the one-point prefix fails if the normalized mean is allowed to exceed one. -/
theorem excessive_density_falsifier :
    positiveSum (fun h => divisorKernel [(1, 2)] h - 1) 1 = 1 := by
  norm_num [positiveSum, divisorKernel]

/-- Reusing a modulus breaks the local-product interpretation. -/
theorem repeated_modulus_falsifier :
    divisorKernel (extendAtoms 2 0 2 [(2, 2)]) 2 = 0 ∧
      (0 + if 2 ∣ 2 then (2 : ℝ) else 0) * divisorKernel [(2, 2)] 2 = 4 := by
  norm_num [extendAtoms, divisorKernel]

end Erdos460.SignedKernel

#print axioms Erdos460.SignedKernel.weighted_positiveSum_nonpos
#print axioms Erdos460.SignedKernel.positiveSum_dvd_indicator
#print axioms Erdos460.SignedKernel.positiveSum_divisorKernel
#print axioms Erdos460.SignedKernel.divisorFloorSum_le
#print axioms Erdos460.SignedKernel.divisor_prefix_nonpos
#print axioms Erdos460.SignedKernel.weighted_divisor_prefix_nonpos
#print axioms Erdos460.SignedKernel.empty_kernel_discrepancy
#print axioms Erdos460.SignedKernel.parity_kernel_mean
#print axioms Erdos460.SignedKernel.nonmonotone_weight_falsifier
#print axioms Erdos460.SignedKernel.excessive_density_falsifier
#print axioms Erdos460.SignedKernel.divisorKernel_extendAtoms
#print axioms Erdos460.SignedKernel.divisorDensity_extendAtoms
#print axioms Erdos460.SignedKernel.admissible_extendAtoms
#print axioms Erdos460.SignedKernel.local_correlation_normalization
#print axioms Erdos460.SignedKernel.local_correlation_coefficients_nonneg
#print axioms Erdos460.SignedKernel.correlationData_step_kernel
#print axioms Erdos460.SignedKernel.correlationData_weighted_nonpos
#print axioms Erdos460.SignedKernel.repeated_modulus_falsifier
