import Lean

namespace Erdos460.SignedKernelRat

/-- Sum over the positive integers 1, ..., N. -/
def positiveSum (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => positiveSum f n + f (n + 1)

@[simp] theorem positiveSum_zero (f : Nat → Rat) : positiveSum f 0 = 0 := rfl
@[simp] theorem positiveSum_succ (f : Nat → Rat) (n : Nat) :
    positiveSum f (n + 1) = positiveSum f n + f (n + 1) := rfl

theorem positiveSum_add (f g : Nat → Rat) (N : Nat) :
    positiveSum (fun h => f h + g h) N = positiveSum f N + positiveSum g N := by
  induction N with
  | zero => simp [Rat.add_zero]
  | succ n ih => simp only [positiveSum_succ, ih]; grind

theorem positiveSum_sub (f g : Nat → Rat) (N : Nat) :
    positiveSum (fun h => f h - g h) N = positiveSum f N - positiveSum g N := by
  induction N with
  | zero => simp [Rat.sub_self]
  | succ n ih => simp only [positiveSum_succ, ih]; grind

theorem positiveSum_mul_const (f : Nat → Rat) (c : Rat) (N : Nat) :
    positiveSum (fun h => f h * c) N = positiveSum f N * c := by
  induction N with
  | zero => simp
  | succ n ih => simp only [positiveSum_succ, ih]; grind

theorem positiveSum_const (c : Rat) (N : Nat) :
    positiveSum (fun _ => c) N = (N : Rat) * c := by
  induction N with
  | zero => simp
  | succ n ih => simp only [positiveSum_succ, ih, Rat.natCast_add, Rat.natCast_ofNat]; grind

theorem positiveSum_congr {f g : Nat → Rat} (N : Nat)
    (h : ∀ i, 0 < i → i ≤ N → f i = g i) : positiveSum f N = positiveSum g N := by
  induction N with
  | zero => rfl
  | succ n ih =>
    rw [positiveSum_succ, positiveSum_succ, ih (fun i hi hin => h i hi (by omega)),
      h (n + 1) (by omega) (by omega)]

theorem positiveSum_mono {f g : Nat → Rat} (N : Nat)
    (h : ∀ i, 0 < i → i ≤ N → f i ≤ g i) : positiveSum f N ≤ positiveSum g N := by
  induction N with
  | zero => exact Rat.le_refl
  | succ n ih =>
    have h1 := ih (fun i hi hin => h i hi (by omega))
    have h2 := h (n + 1) (by omega) (by omega)
    simp only [positiveSum_succ]
    grind

/-- Exact finite Abel consequence, requiring only signed prefix bounds. -/
theorem weighted_positiveSum_nonpos (f w : Nat → Rat) (N : Nat)
    (hp : ∀ k, k ≤ N → positiveSum f k ≤ 0)
    (hw : ∀ i, 0 < i → i ≤ N → 0 ≤ w i)
    (ha : ∀ i j, 0 < i → i ≤ j → j ≤ N → w j ≤ w i) :
    positiveSum (fun i => f i * w i) N ≤ 0 := by
  induction N generalizing w with
  | zero => exact Rat.le_refl
  | succ n ih =>
    have hprefix : ∀ k, k ≤ n → positiveSum f k ≤ 0 :=
      fun k hk => hp k (by omega)
    have hnonneg : ∀ i, 0 < i → i ≤ n → 0 ≤ w i - w (n + 1) := by
      intro i hi hin
      exact (Rat.le_iff_sub_nonneg _ _).mp (ha i (n + 1) hi (by omega) (by omega))
    have hanti : ∀ i j, 0 < i → i ≤ j → j ≤ n →
        w j - w (n + 1) ≤ w i - w (n + 1) := by
      intro i j hi hij hjn
      have := ha i j hi hij (by omega)
      grind
    have hsmall := ih (fun i => w i - w (n + 1)) hprefix hnonneg hanti
    have hlast0 := Rat.mul_le_mul_of_nonneg_right (hp (n + 1) (by omega))
      (hw (n + 1) (by omega) (by omega))
    have hlast : positiveSum f (n + 1) * w (n + 1) ≤ 0 := by
      simpa using hlast0
    have heq : positiveSum (fun i => f i * (w i - w (n + 1))) n =
        positiveSum (fun i => f i * w i) n - positiveSum f n * w (n + 1) := by
      calc
        _ = positiveSum (fun i => f i * w i - f i * w (n + 1)) n := by
          apply positiveSum_congr; intros; grind
        _ = _ := by rw [positiveSum_sub, positiveSum_mul_const]
    rw [heq] at hsmall
    simp only [positiveSum_succ] at hlast ⊢
    grind

/-- Counting positive multiples has no endpoint loss, even at modulus zero. -/
theorem positiveSum_dvd_indicator (d H : Nat) :
    positiveSum (fun h => if d ∣ h then (1 : Rat) else 0) H = (H / d : Nat) := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [positiveSum_succ, ih, Nat.succ_div]
    split <;> simp_all [Rat.natCast_add, Rat.add_zero]

/-- A finite nonnegative divisor expansion; repeated moduli are permitted. -/
def divisorKernel : List (Nat × Rat) → Nat → Rat
  | [], _ => 0
  | (d, c) :: D, h => (if d ∣ h then c else 0) + divisorKernel D h

/-- Exact complete-period mean when the moduli are positive. -/
def divisorDensity : List (Nat × Rat) → Rat
  | [] => 0
  | (d, c) :: D => c / (d : Rat) + divisorDensity D

def divisorFloorSum : List (Nat × Rat) → Nat → Rat
  | [], _ => 0
  | (d, c) :: D, H => (H / d : Nat) * c + divisorFloorSum D H

/-- Positivity is local to the actual atoms; zero moduli are excluded. -/
def Admissible (D : List (Nat × Rat)) : Prop :=
  ∀ z ∈ D, 0 < z.1 ∧ 0 ≤ z.2

theorem positiveSum_divisorKernel (D : List (Nat × Rat)) (H : Nat) :
    positiveSum (divisorKernel D) H = divisorFloorSum D H := by
  induction D with
  | nil => simp [divisorKernel, divisorFloorSum, positiveSum_const]
  | cons z D ih =>
    rcases z with ⟨d, c⟩
    change positiveSum (fun h => (if d ∣ h then c else 0) + divisorKernel D h) H = _
    rw [positiveSum_add, ih]
    have hx : positiveSum (fun h => if d ∣ h then c else 0) H = (H / d : Nat) * c := by
      calc
        _ = positiveSum (fun h => (if d ∣ h then (1 : Rat) else 0) * c) H := by
          apply positiveSum_congr
          intro h _ _
          split <;> simp_all
        _ = _ := by rw [positiveSum_mul_const, positiveSum_dvd_indicator]
    rw [hx]
    rfl

theorem cast_nat_div_le (H d : Nat) (hd : 0 < d) :
    ((H / d : Nat) : Rat) ≤ (H : Rat) / (d : Rat) := by
  have hdR : (0 : Rat) < d := Rat.natCast_pos.mpr hd
  apply Rat.le_of_mul_le_mul_right (c := (d : Rat)) _ hdR
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hdR)]
  have h := Rat.natCast_le_natCast.mpr (Nat.div_mul_le_self H d)
  simpa only [Rat.natCast_mul] using h

theorem divisorFloorSum_le (D : List (Nat × Rat)) (H : Nat) (hD : Admissible D) :
    divisorFloorSum D H ≤ (H : Rat) * divisorDensity D := by
  induction D with
  | nil => simp [divisorFloorSum, divisorDensity]
  | cons z D ih =>
    rcases z with ⟨d, c⟩
    have hz : 0 < d ∧ 0 ≤ c := hD (d, c) (by simp)
    have htail : Admissible D := by
      intro z hz
      exact hD z (by simp [hz])
    have hterm := Rat.mul_le_mul_of_nonneg_right (cast_nat_div_le H d hz.1) hz.2
    have hrest := ih htail
    simp only [divisorFloorSum, divisorDensity]
    calc
      _ ≤ ((H : Rat) / (d : Rat)) * c + (H : Rat) * divisorDensity D :=
        by grind
      _ = _ := by simp only [Rat.div_def]; grind

/-- Signed prefix cancellation follows from positive coefficients and mean at most one.
This retains the sign discarded by an absolute-value singular-series estimate. -/
theorem divisor_prefix_nonpos (D : List (Nat × Rat)) (H : Nat)
    (hD : Admissible D) (hmean : divisorDensity D ≤ 1) :
    positiveSum (fun h => divisorKernel D h - 1) H ≤ 0 := by
  rw [positiveSum_sub, positiveSum_divisorKernel, positiveSum_const]
  have hfloor := divisorFloorSum_le D H hD
  have hscale := Rat.mul_le_mul_of_nonneg_left hmean (Rat.natCast_nonneg (a := H))
  grind

/-- The finite monotone-weight covariance row, with no distributional hypotheses. -/
theorem weighted_divisor_prefix_nonpos (D : List (Nat × Rat)) (w : Nat → Rat) (H : Nat)
    (hD : Admissible D) (hmean : divisorDensity D ≤ 1)
    (hw : ∀ i, 0 < i → i ≤ H → 0 ≤ w i)
    (ha : ∀ i j, 0 < i → i ≤ j → j ≤ H → w j ≤ w i) :
    positiveSum (fun h => (divisorKernel D h - 1) * w h) H ≤ 0 := by
  exact weighted_positiveSum_nonpos _ w H
    (fun k _ => divisor_prefix_nonpos D k hD hmean) hw ha


/-- Normalized parity kernel; a nonmonotone weight selects its positive spike. -/
theorem nonmonotone_weight_falsifier :
    divisorDensity [(2, (2 : Rat))] = 1 ∧
    positiveSum (fun h => (divisorKernel [(2, (2 : Rat))] h - 1) *
      (if h = 2 then 1 else 0)) 2 = 1 := by
  constructor
  · change (2 / 2 + 0 : Rat) = 1
    have htwo : (2 : Rat) ≠ 0 := by decide
    have h := Rat.mul_div_cancel (a := (1 : Rat)) (b := (2 : Rat)) htwo
    simpa only [Rat.one_mul, Rat.add_zero] using h
  · change (0 + ((0 + 0 - 1) * 0) + ((2 + 0 - 1) * 1) : Rat) = 1
    grind

/-- The mean bound is necessary: a constant kernel of mean two has positive discrepancy. -/
theorem excessive_density_falsifier :
    positiveSum (fun h => divisorKernel [(1, (2 : Rat))] h - 1) 1 = 1 := by
  change (0 + (2 + 0 - 1) : Rat) = 1
  grind

end Erdos460.SignedKernelRat

#print axioms Erdos460.SignedKernelRat.weighted_positiveSum_nonpos
#print axioms Erdos460.SignedKernelRat.positiveSum_dvd_indicator
#print axioms Erdos460.SignedKernelRat.positiveSum_divisorKernel
#print axioms Erdos460.SignedKernelRat.cast_nat_div_le
#print axioms Erdos460.SignedKernelRat.divisorFloorSum_le
#print axioms Erdos460.SignedKernelRat.divisor_prefix_nonpos
#print axioms Erdos460.SignedKernelRat.weighted_divisor_prefix_nonpos
#print axioms Erdos460.SignedKernelRat.nonmonotone_weight_falsifier
#print axioms Erdos460.SignedKernelRat.excessive_density_falsifier
