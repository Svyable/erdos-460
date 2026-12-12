import Lean

/-!
# Finite empirical transfer of signed covariance bounds

Core-only Lean 4.36.0. All sums are exact rational sums over lists; repeated
samples are counted with multiplicity. The reference table and the empirical
marginal/pair estimates are explicit hypotheses, including diagonal pairs.

This proves the finite algebraic transfer needed in FullVarianceLogShells.md.
It does not supply a sieve estimate, an asymptotic limit, or a pointwise
resolution of Erdos #460. No claim of mathematical priority is made.
-/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

namespace Erdos460.EmpiricalMomentTransfer

variable {α β ι Ω : Type}

def sumOn {α : Type} : List α → (α → Rat) → Rat
  | [], _ => 0
  | a :: xs, f => f a + sumOn xs f

theorem sumOn_congr (xs : List α) (f g : α → Rat)
    (h : ∀ a ∈ xs, f a = g a) : sumOn xs f = sumOn xs g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have ha := h a (by simp)
    have ht := ih (fun b hb => h b (by simp [hb]))
    simp only [sumOn]
    rw [ha, ht]

theorem sumOn_zero (xs : List α) : sumOn xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [sumOn, ih, Rat.zero_add]

theorem sumOn_add (xs : List α) (f g : α → Rat) :
    sumOn xs (fun a => f a + g a) = sumOn xs f + sumOn xs g := by
  induction xs with
  | nil => simp only [sumOn, Rat.zero_add]
  | cons a xs ih =>
    simp only [sumOn, ih]
    grind

theorem sumOn_sub (xs : List α) (f g : α → Rat) :
    sumOn xs (fun a => f a - g a) = sumOn xs f - sumOn xs g := by
  induction xs with
  | nil => simp only [sumOn]; grind
  | cons a xs ih =>
    simp only [sumOn, ih]
    grind

theorem sumOn_mul_left (xs : List α) (c : Rat) (f : α → Rat) :
    sumOn xs (fun a => c * f a) = c * sumOn xs f := by
  induction xs with
  | nil => simp only [sumOn, Rat.mul_zero]
  | cons a xs ih =>
    simp only [sumOn, ih]
    grind

theorem sumOn_mul_right (xs : List α) (f : α → Rat) (c : Rat) :
    sumOn xs (fun a => f a * c) = sumOn xs f * c := by
  induction xs with
  | nil => simp only [sumOn, Rat.zero_mul]
  | cons a xs ih =>
    simp only [sumOn, ih]
    grind

theorem sumOn_const (xs : List α) (c : Rat) :
    sumOn xs (fun _ => c) = (xs.length : Rat) * c := by
  induction xs with
  | nil => simp only [sumOn, List.length_nil, Rat.natCast_ofNat, Rat.zero_mul]
  | cons a xs ih =>
    simp only [sumOn, ih, List.length_cons, Rat.natCast_add, Rat.natCast_ofNat]
    grind

theorem sumOn_nonneg (xs : List α) (f : α → Rat)
    (h : ∀ a ∈ xs, 0 ≤ f a) : 0 ≤ sumOn xs f := by
  induction xs with
  | nil => simp only [sumOn]; decide
  | cons a xs ih =>
    have ha := h a (by simp)
    have ht := ih (fun b hb => h b (by simp [hb]))
    simp only [sumOn]
    grind

theorem sumOn_mono (xs : List α) (f g : α → Rat)
    (h : ∀ a ∈ xs, f a ≤ g a) : sumOn xs f ≤ sumOn xs g := by
  induction xs with
  | nil => simp only [sumOn]; decide
  | cons a xs ih =>
    have ha := h a (by simp)
    have ht := ih (fun b hb => h b (by simp [hb]))
    simp only [sumOn]
    grind

theorem sumOn_swap (xs : List α) (ys : List β) (f : α → β → Rat) :
    sumOn xs (fun a => sumOn ys (f a)) =
      sumOn ys (fun b => sumOn xs (fun a => f a b)) := by
  induction xs with
  | nil => simp only [sumOn, sumOn_zero]
  | cons a xs ih =>
    simp only [sumOn, sumOn_add, ih]

theorem sumOn_mul_sumOn (xs : List α) (ys : List β) (f : α → Rat) (g : β → Rat) :
    sumOn xs f * sumOn ys g =
      sumOn xs (fun a => sumOn ys (fun b => f a * g b)) := by
  calc
    sumOn xs f * sumOn ys g = sumOn xs (fun a => f a * sumOn ys g) :=
      (sumOn_mul_right xs f _).symm
    _ = sumOn xs (fun a => sumOn ys (fun b => f a * g b)) := by
      apply sumOn_congr
      intro a _
      exact (sumOn_mul_left ys (f a) g).symm

def weightMass (coords : List ι) (w : ι → Rat) : Rat := sumOn coords w

def referenceMean (coords : List ι) (w q : ι → Rat) : Rat :=
  sumOn coords (fun i => w i * q i)

def observation (coords : List ι) (w : ι → Rat) (I : ι → Ω → Rat) (x : Ω) : Rat :=
  sumOn coords (fun i => w i * I i x)

def referencePairMoment (coords : List ι) (w : ι → Rat) (Q : ι → ι → Rat) : Rat :=
  sumOn coords (fun i => sumOn coords (fun j => w i * w j * Q i j))

def signedReferenceCovariance (coords : List ι) (w q : ι → Rat)
    (Q : ι → ι → Rat) : Rat :=
  sumOn coords (fun i => sumOn coords (fun j =>
    w i * w j * (Q i j - q i * q j)))

theorem first_moment_expansion (samples : List Ω) (coords : List ι)
    (w : ι → Rat) (I : ι → Ω → Rat) :
    sumOn samples (observation coords w I) =
      sumOn coords (fun i => w i * sumOn samples (I i)) := by
  unfold observation
  rw [sumOn_swap]
  apply sumOn_congr
  intro i _
  exact sumOn_mul_left samples (w i) (I i)

theorem second_moment_expansion (samples : List Ω) (coords : List ι)
    (w : ι → Rat) (I : ι → Ω → Rat) :
    sumOn samples (fun x => observation coords w I x * observation coords w I x) =
      sumOn coords (fun i => sumOn coords (fun j =>
        (w i * w j) * sumOn samples (fun x => I i x * I j x))) := by
  calc
    sumOn samples (fun x => observation coords w I x * observation coords w I x) =
      sumOn samples (fun x => sumOn coords (fun i => sumOn coords (fun j =>
        (w i * w j) * (I i x * I j x)))) := by
        apply sumOn_congr
        intro x _
        unfold observation
        rw [sumOn_mul_sumOn]
        apply sumOn_congr
        intro i _
        apply sumOn_congr
        intro j _
        grind
    _ = _ := by
      rw [sumOn_swap]
      apply sumOn_congr
      intro i _
      rw [sumOn_swap]
      apply sumOn_congr
      intro j _
      exact sumOn_mul_left samples (w i * w j) (fun x => I i x * I j x)

theorem centered_second_moment_identity (samples : List Ω) (X : Ω → Rat) (μ : Rat) :
    sumOn samples (fun x => (X x - μ) * (X x - μ)) =
      sumOn samples (fun x => X x * X x) -
        2 * μ * sumOn samples X + (samples.length : Rat) * (μ * μ) := by
  calc
    sumOn samples (fun x => (X x - μ) * (X x - μ)) =
      sumOn samples (fun x => X x * X x - (2 * μ) * X x + μ * μ) := by
        apply sumOn_congr
        intro x _
        grind
    _ = _ := by
      rw [sumOn_add, sumOn_sub, sumOn_mul_left, sumOn_const]

theorem signed_reference_covariance_eq (coords : List ι) (w q : ι → Rat)
    (Q : ι → ι → Rat) :
    signedReferenceCovariance coords w q Q =
      referencePairMoment coords w Q -
        referenceMean coords w q * referenceMean coords w q := by
  unfold signedReferenceCovariance referencePairMoment referenceMean
  rw [sumOn_mul_sumOn]
  calc
    sumOn coords (fun i => sumOn coords (fun j =>
      w i * w j * (Q i j - q i * q j))) =
      sumOn coords (fun i => sumOn coords (fun j =>
        w i * w j * Q i j - (w i * q i) * (w j * q j))) := by
          apply sumOn_congr
          intro i _
          apply sumOn_congr
          intro j _
          grind
    _ = _ := by simp only [sumOn_sub]

theorem referenceMean_nonneg (coords : List ι) (w q : ι → Rat)
    (hw : ∀ i ∈ coords, 0 ≤ w i) (hq : ∀ i ∈ coords, 0 ≤ q i) :
    0 ≤ referenceMean coords w q := by
  apply sumOn_nonneg
  intro i hi
  exact Rat.mul_nonneg (hw i hi) (hq i hi)

theorem referenceMean_le_weightMass (coords : List ι) (w q : ι → Rat)
    (hw : ∀ i ∈ coords, 0 ≤ w i) (hq : ∀ i ∈ coords, q i ≤ 1) :
    referenceMean coords w q ≤ weightMass coords w := by
  apply sumOn_mono
  intro i hi
  have h := Rat.mul_le_mul_of_nonneg_left (hq i hi) (hw i hi)
  simpa only [Rat.mul_one] using h

theorem weighted_first_moment_lower (samples : List Ω) (coords : List ι)
    (w q : ι → Rat) (I : ι → Ω → Rat) (ε r : Rat)
    (hw : ∀ i ∈ coords, 0 ≤ w i)
    (hmarginal : ∀ i ∈ coords,
      (samples.length : Rat) * ((1 - ε) * q i - r) ≤ sumOn samples (I i)) :
    (samples.length : Rat) * ((1 - ε) * referenceMean coords w q -
      r * weightMass coords w) ≤ sumOn samples (observation coords w I) := by
  have heq : sumOn coords (fun i =>
      w i * ((samples.length : Rat) * ((1 - ε) * q i - r))) =
      (samples.length : Rat) * ((1 - ε) * referenceMean coords w q -
        r * weightMass coords w) := by
    calc
      sumOn coords (fun i =>
        w i * ((samples.length : Rat) * ((1 - ε) * q i - r))) =
        sumOn coords (fun i => ((samples.length : Rat) * (1 - ε)) * (w i * q i) -
          ((samples.length : Rat) * r) * w i) := by
            apply sumOn_congr
            intro i _
            grind
      _ = _ := by
        rw [sumOn_sub, sumOn_mul_left, sumOn_mul_left]
        unfold referenceMean weightMass
        grind
  rw [← heq, first_moment_expansion]
  apply sumOn_mono
  intro i hi
  exact Rat.mul_le_mul_of_nonneg_left (hmarginal i hi) (hw i hi)

theorem weighted_second_moment_upper (samples : List Ω) (coords : List ι)
    (w : ι → Rat) (I : ι → Ω → Rat) (Q : ι → ι → Rat) (ε r : Rat)
    (hw : ∀ i ∈ coords, 0 ≤ w i)
    (hpair : ∀ i ∈ coords, ∀ j ∈ coords,
      sumOn samples (fun x => I i x * I j x) ≤
        (samples.length : Rat) * ((1 + ε) * Q i j + r)) :
    sumOn samples (fun x => observation coords w I x * observation coords w I x) ≤
      (samples.length : Rat) * ((1 + ε) * referencePairMoment coords w Q +
        r * (weightMass coords w * weightMass coords w)) := by
  have heq : sumOn coords (fun i => sumOn coords (fun j =>
      (w i * w j) * ((samples.length : Rat) * ((1 + ε) * Q i j + r)))) =
      (samples.length : Rat) * ((1 + ε) * referencePairMoment coords w Q +
        r * (weightMass coords w * weightMass coords w)) := by
    calc
      sumOn coords (fun i => sumOn coords (fun j =>
        (w i * w j) * ((samples.length : Rat) * ((1 + ε) * Q i j + r)))) =
        sumOn coords (fun i => sumOn coords (fun j =>
          ((samples.length : Rat) * (1 + ε)) * (w i * w j * Q i j) +
            ((samples.length : Rat) * r) * (w i * w j))) := by
              apply sumOn_congr
              intro i _
              apply sumOn_congr
              intro j _
              grind
      _ = _ := by
        simp only [sumOn_add, sumOn_mul_left, sumOn_mul_right]
        unfold referencePairMoment weightMass
        grind
  rw [second_moment_expansion, ← heq]
  apply sumOn_mono
  intro i hi
  apply sumOn_mono
  intro j hj
  exact Rat.mul_le_mul_of_nonneg_left (hpair i hi j hj)
    (Rat.mul_nonneg (hw i hi) (hw j hj))

/-- Division-free empirical MSE bound. No sign assumption on r or D is needed
for this precise form. All required first and second moment hypotheses are
stated on the actual finite samples. -/
theorem empirical_centered_second_moment_le_precise
    (samples : List Ω) (coords : List ι) (w q : ι → Rat)
    (I : ι → Ω → Rat) (Q : ι → ι → Rat) (D ε r : Rat)
    (hw : ∀ i ∈ coords, 0 ≤ w i)
    (hq : ∀ i ∈ coords, 0 ≤ q i)
    (hε : 0 ≤ ε)
    (hreference : referencePairMoment coords w Q ≤
      referenceMean coords w q * referenceMean coords w q + D)
    (hmarginal : ∀ i ∈ coords,
      (samples.length : Rat) * ((1 - ε) * q i - r) ≤ sumOn samples (I i))
    (hpair : ∀ i ∈ coords, ∀ j ∈ coords,
      sumOn samples (fun x => I i x * I j x) ≤
        (samples.length : Rat) * ((1 + ε) * Q i j + r)) :
    sumOn samples (fun x =>
      (observation coords w I x - referenceMean coords w q) *
        (observation coords w I x - referenceMean coords w q)) ≤
      (samples.length : Rat) * ((1 + ε) * D +
        3 * ε * (referenceMean coords w q * referenceMean coords w q) +
        r * (weightMass coords w * weightMass coords w +
          2 * referenceMean coords w q * weightMass coords w)) := by
  have hm : 0 ≤ (samples.length : Rat) := Rat.natCast_nonneg
  have hμ := referenceMean_nonneg coords w q hw hq
  have hfirst := weighted_first_moment_lower samples coords w q I ε r hw hmarginal
  have hsecond := weighted_second_moment_upper samples coords w I Q ε r hw hpair
  have hR := Rat.mul_le_mul_of_nonneg_left hreference
    (Rat.mul_nonneg hm (show 0 ≤ 1 + ε by grind))
  have hF := Rat.mul_le_mul_of_nonneg_left hfirst
    (show 0 ≤ 2 * referenceMean coords w q by grind)
  rw [centered_second_moment_identity]
  grind

/-- For probability-valued marginals, the additive error is at most 3 r W^2. -/
theorem empirical_centered_second_moment_le
    (samples : List Ω) (coords : List ι) (w q : ι → Rat)
    (I : ι → Ω → Rat) (Q : ι → ι → Rat) (D ε r : Rat)
    (hw : ∀ i ∈ coords, 0 ≤ w i)
    (hq : ∀ i ∈ coords, 0 ≤ q i ∧ q i ≤ 1)
    (hε : 0 ≤ ε) (hr : 0 ≤ r)
    (hreference : referencePairMoment coords w Q ≤
      referenceMean coords w q * referenceMean coords w q + D)
    (hmarginal : ∀ i ∈ coords,
      (samples.length : Rat) * ((1 - ε) * q i - r) ≤ sumOn samples (I i))
    (hpair : ∀ i ∈ coords, ∀ j ∈ coords,
      sumOn samples (fun x => I i x * I j x) ≤
        (samples.length : Rat) * ((1 + ε) * Q i j + r)) :
    sumOn samples (fun x =>
      (observation coords w I x - referenceMean coords w q) *
        (observation coords w I x - referenceMean coords w q)) ≤
      (samples.length : Rat) * ((1 + ε) * D +
        3 * ε * (referenceMean coords w q * referenceMean coords w q) +
        3 * r * (weightMass coords w * weightMass coords w)) := by
  have hprecise := empirical_centered_second_moment_le_precise samples coords w q I Q
    D ε r hw (fun i hi => (hq i hi).1) hε hreference hmarginal hpair
  have hW : 0 ≤ weightMass coords w := sumOn_nonneg coords w hw
  have hμW := referenceMean_le_weightMass coords w q hw (fun i hi => (hq i hi).2)
  have hproduct := Rat.mul_le_mul_of_nonneg_right hμW hW
  have herror := Rat.mul_le_mul_of_nonneg_left hproduct
    (Rat.mul_nonneg (Rat.natCast_nonneg (a := samples.length)) hr)
  grind

/-- Direct landing interface for a proved signed CRT covariance bound. -/
theorem empirical_centered_second_moment_le_of_signed_reference
    (samples : List Ω) (coords : List ι) (w q : ι → Rat)
    (I : ι → Ω → Rat) (Q : ι → ι → Rat) (D ε r : Rat)
    (hw : ∀ i ∈ coords, 0 ≤ w i)
    (hq : ∀ i ∈ coords, 0 ≤ q i ∧ q i ≤ 1)
    (hε : 0 ≤ ε) (hr : 0 ≤ r)
    (hsigned : signedReferenceCovariance coords w q Q ≤ D)
    (hmarginal : ∀ i ∈ coords,
      (samples.length : Rat) * ((1 - ε) * q i - r) ≤ sumOn samples (I i))
    (hpair : ∀ i ∈ coords, ∀ j ∈ coords,
      sumOn samples (fun x => I i x * I j x) ≤
        (samples.length : Rat) * ((1 + ε) * Q i j + r)) :
    sumOn samples (fun x =>
      (observation coords w I x - referenceMean coords w q) *
        (observation coords w I x - referenceMean coords w q)) ≤
      (samples.length : Rat) * ((1 + ε) * D +
        3 * ε * (referenceMean coords w q * referenceMean coords w q) +
        3 * r * (weightMass coords w * weightMass coords w)) := by
  apply empirical_centered_second_moment_le samples coords w q I Q D ε r
    hw hq hε hr
  · rw [signed_reference_covariance_eq] at hsigned
    grind
  · exact hmarginal
  · exact hpair

#print axioms first_moment_expansion
#print axioms second_moment_expansion
#print axioms centered_second_moment_identity
#print axioms signed_reference_covariance_eq
#print axioms weighted_first_moment_lower
#print axioms weighted_second_moment_upper
#print axioms empirical_centered_second_moment_le_precise
#print axioms empirical_centered_second_moment_le
#print axioms empirical_centered_second_moment_le_of_signed_reference

end Erdos460.EmpiricalMomentTransfer
