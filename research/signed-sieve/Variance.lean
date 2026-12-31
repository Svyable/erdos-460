import «research».«signed-sieve».Prefix

/-! Finite rational variance assembly for the signed sieve.
Expectations, covariances and variances are literal finite sums.
No independence is assumed; the exact pair-law input remains explicit.
-/
set_option autoImplicit false
set_option warningAsError true
namespace Erdos460.SignedSieve.Variance
open Erdos460.SignedSieve

theorem sumR_congr (f g : Nat → Rat) (n : Nat)
    (h : ∀ i, i < n → f i = g i) : sumR f n = sumR g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumR, sumR, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem sumR_nonneg (f : Nat → Rat) (n : Nat)
    (h : ∀ i, i < n → 0 ≤ f i) : 0 ≤ sumR f n := by
  induction n with
  | zero => simp [sumR]
  | succ n ih =>
    have h₁ := ih (fun i hi => h i (by omega))
    have h₂ := h n (by omega)
    simp only [sumR]
    grind

theorem sumR_le (f g : Nat → Rat) (n : Nat)
    (h : ∀ i, i < n → f i ≤ g i) : sumR f n ≤ sumR g n := by
  have hs := sumR_nonpos (fun i => f i - g i) n
    (fun i hi => by have hh := h i hi; grind)
  rw [sumR_sub] at hs
  grind

theorem sumR_scale_right (c : Rat) (f : Nat → Rat) (n : Nat) :
    sumR (fun i => f i * c) n = sumR f n * c := by
  have he : (fun i => f i * c) = (fun i => c * f i) := by
    funext i
    grind
  rw [he, sumR_scale]
  grind

theorem sumR_comm (f : Nat → Nat → Rat) (m n : Nat) :
    sumR (fun i => sumR (f i) n) m =
      sumR (fun j => sumR (fun i => f i j) m) n := by
  induction m with
  | zero => simp [sumR, sumR_const]
  | succ m ih =>
    simp only [sumR]
    rw [sumR_add, ih]

/-- Exact finite probability weights; zero-weight outcomes are permitted. -/
structure Law where
  size : Nat
  prob : Nat → Rat
  nonneg : ∀ x, x < size → 0 ≤ prob x
  total : sumR prob size = 1

def expect (P : Law) (f : Nat → Rat) : Rat :=
  sumR (fun x => P.prob x * f x) P.size

theorem expect_congr (P : Law) (f g : Nat → Rat)
    (h : ∀ x, x < P.size → f x = g x) : expect P f = expect P g := by
  apply sumR_congr
  intro x hx
  rw [h x hx]

theorem expect_const (P : Law) (c : Rat) : expect P (fun _ => c) = c := by
  unfold expect
  rw [sumR_scale_right, P.total]
  simp

theorem expect_add (P : Law) (f g : Nat → Rat) :
    expect P (fun x => f x + g x) = expect P f + expect P g := by
  unfold expect
  have he : (fun x => P.prob x * (f x + g x)) =
      (fun x => P.prob x * f x + P.prob x * g x) := by
    funext x
    grind
  rw [he, sumR_add]

theorem expect_sub (P : Law) (f g : Nat → Rat) :
    expect P (fun x => f x - g x) = expect P f - expect P g := by
  unfold expect
  have he : (fun x => P.prob x * (f x - g x)) =
      (fun x => P.prob x * f x - P.prob x * g x) := by
    funext x
    grind
  rw [he, sumR_sub]

theorem expect_scale (P : Law) (c : Rat) (f : Nat → Rat) :
    expect P (fun x => c * f x) = c * expect P f := by
  unfold expect
  have he : (fun x => P.prob x * (c * f x)) =
      (fun x => c * (P.prob x * f x)) := by
    funext x
    grind
  rw [he, sumR_scale]

theorem expect_sum (P : Law) (f : Nat → Nat → Rat) (h : Nat) :
    expect P (fun x => sumR (fun i => f i x) h) =
      sumR (fun i => expect P (f i)) h := by
  induction h with
  | zero => simp [sumR, expect_const]
  | succ h ih =>
    simp only [sumR]
    rw [expect_add, ih]

theorem expect_nonneg (P : Law) (f : Nat → Rat)
    (h : ∀ x, x < P.size → 0 ≤ f x) : 0 ≤ expect P f :=
  sumR_nonneg _ _ (fun x hx => Rat.mul_nonneg (P.nonneg x hx) (h x hx))

theorem expect_le (P : Law) (f g : Nat → Rat)
    (h : ∀ x, x < P.size → f x ≤ g x) : expect P f ≤ expect P g :=
  sumR_le _ _ _ (fun x hx => Rat.mul_le_mul_of_nonneg_left (h x hx) (P.nonneg x hx))

def covariance (P : Law) (f g : Nat → Rat) : Rat :=
  expect P (fun x => f x * g x) - expect P f * expect P g

/-- Literal centered-square expectation. -/
def variance (P : Law) (f : Nat → Rat) : Rat :=
  expect P (fun x => (f x - expect P f) * (f x - expect P f))

theorem square_nonneg (r : Rat) : 0 ≤ r * r := by
  by_cases h : 0 ≤ r
  · exact Rat.mul_nonneg h h
  · have hn : 0 ≤ -r := by grind
    have hs := Rat.mul_nonneg hn hn
    have he : (-r) * (-r) = r * r := by grind
    rwa [he] at hs

theorem variance_nonneg (P : Law) (f : Nat → Rat) : 0 ≤ variance P f :=
  expect_nonneg P _ (fun _ _ => square_nonneg _)

theorem covariance_symm (P : Law) (f g : Nat → Rat) :
    covariance P f g = covariance P g f := by
  have he : (fun x => f x * g x) = (fun x => g x * f x) := by
    funext x
    grind
  unfold covariance
  rw [he]
  grind

theorem variance_eq_covariance (P : Law) (f : Nat → Rat) :
    variance P f = covariance P f f := by
  have he : (fun x => (f x - expect P f) * (f x - expect P f)) =
      (fun x => (f x * f x - (2 * expect P f) * f x) +
        expect P f * expect P f) := by
    funext x
    grind
  unfold variance covariance
  rw [he, expect_add, expect_sub, expect_scale, expect_const]
  grind

theorem covariance_sum_left (P : Law) (f : Nat → Nat → Rat)
    (g : Nat → Rat) (h : Nat) :
    covariance P (fun x => sumR (fun i => f i x) h) g =
      sumR (fun i => covariance P (f i) g) h := by
  unfold covariance
  have he : (fun x => sumR (fun i => f i x) h * g x) =
      (fun x => sumR (fun i => f i x * g x) h) := by
    funext x
    rw [sumR_scale_right]
  rw [he, expect_sum, expect_sum, ← sumR_scale_right, ← sumR_sub]

theorem covariance_sum_right (P : Law) (f : Nat → Rat)
    (g : Nat → Nat → Rat) (h : Nat) :
    covariance P f (fun x => sumR (fun i => g i x) h) =
      sumR (fun i => covariance P f (g i)) h := by
  rw [covariance_symm, covariance_sum_left]
  apply sumR_congr
  intro i _
  exact covariance_symm P _ _

theorem covariance_scale_left (P : Law) (f g : Nat → Rat) (c : Rat) :
    covariance P (fun x => c * f x) g = c * covariance P f g := by
  unfold covariance
  have he : (fun x => c * f x * g x) = (fun x => c * (f x * g x)) := by
    funext x
    grind
  rw [he, expect_scale, expect_scale]
  grind

theorem covariance_scale_right (P : Law) (f g : Nat → Rat) (c : Rat) :
    covariance P f (fun x => c * g x) = c * covariance P f g := by
  rw [covariance_symm, covariance_scale_left, covariance_symm P g f]

def weighted (X : Nat → Nat → Rat) (w : Nat → Rat) (h x : Nat) : Rat :=
  sumR (fun i => w i * X i x) h

/-- Exact covariance-matrix identity for any finite random variables. -/
theorem variance_weighted_matrix (P : Law) (X : Nat → Nat → Rat)
    (w : Nat → Rat) (h : Nat) :
    variance P (weighted X w h) =
      sumR (fun i => sumR (fun j =>
        (w i * w j) * covariance P (X i) (X j)) h) h := by
  rw [variance_eq_covariance]
  unfold weighted
  rw [covariance_sum_left]
  apply sumR_congr
  intro i _
  rw [covariance_sum_right]
  apply sumR_congr
  intro j _
  rw [covariance_scale_left, covariance_scale_right]
  grind

theorem sumR_if_eq (f : Nat → Rat) (i n : Nat) :
    sumR (fun j => if i = j then f j else 0) n =
      if i < n then f i else 0 := by
  induction n with
  | zero => simp [sumR]
  | succ n ih =>
    rw [sumR, ih]
    by_cases he : i = n
    · subst i
      simp <;> grind
    · by_cases hi : i < n
      · have hi' : i < n+1 := by omega
        simp [he, hi, hi'] <;> grind
      · have hi' : ¬ i < n+1 := by omega
        simp [he, hi, hi'] <;> grind

/-- Exact diagonal / upper-triangle decomposition of a symmetric matrix. -/
theorem symmetric_matrix_sum (K : Nat → Nat → Rat) (n : Nat)
    (hsym : ∀ i j, i < n → j < n → K i j = K j i) :
    sumR (fun i => sumR (K i) n) n =
      sumR (fun i => K i i) n +
        2 * sumR (fun i => sumR (fun j => if i < j then K i j else 0) n) n := by
  let D := fun i j => if i = j then K i j else 0
  let U := fun i j => if i < j then K i j else 0
  let L := fun i j => if j < i then K i j else 0
  have hp : ∀ i j, K i j = D i j + U i j + L i j := by
    intro i j
    by_cases he : i = j
    · subst j
      simp [D, U, L] <;> grind
    · by_cases hl : i < j
      · have hnl : ¬ j < i := by omega
        simp [D, U, L, he, hl, hnl] <;> grind
      · have hlt : j < i := by omega
        simp [D, U, L, he, hl, hlt] <;> grind
  have ht : sumR (fun i => sumR (K i) n) n =
      sumR (fun i => sumR (D i) n) n +
      sumR (fun i => sumR (U i) n) n +
      sumR (fun i => sumR (L i) n) n := by
    calc
      _ = sumR (fun i => sumR (fun j => D i j + U i j + L i j) n) n := by
        apply sumR_congr
        intro i _
        exact sumR_congr _ _ _ (fun j _ => hp i j)
      _ = _ := by simp only [sumR_add]
  have hd : sumR (fun i => sumR (D i) n) n = sumR (fun i => K i i) n := by
    apply sumR_congr
    intro i hi
    change sumR (fun j => if i = j then K i j else 0) n = K i i
    rw [sumR_if_eq]
    simp [hi]
  have hl : sumR (fun i => sumR (L i) n) n = sumR (fun i => sumR (U i) n) n := by
    rw [sumR_comm]
    apply sumR_congr
    intro i hi
    apply sumR_congr
    intro j hj
    by_cases hij : i < j
    · simpa [L, U, hij] using hsym j i hj hi
    · simp [L, U, hij]
  rw [ht, hd, hl]
  change sumR (fun i => K i i) n +
      sumR (fun i => sumR (U i) n) n + sumR (fun i => sumR (U i) n) n = _
  unfold U
  grind

/-- Signed upper row sums suffice; individual covariances may be positive. -/
theorem variance_le_diagonal (P : Law) (X : Nat → Nat → Rat)
    (w : Nat → Rat) (h : Nat)
    (hw : ∀ i, i < h → 0 ≤ w i)
    (hrow : ∀ i, i < h →
      sumR (fun j => if i < j then w j * covariance P (X i) (X j) else 0) h ≤ 0) :
    variance P (weighted X w h) ≤
      sumR (fun i => (w i * w i) * variance P (X i)) h := by
  let K := fun i j => (w i * w j) * covariance P (X i) (X j)
  have hs : ∀ i j, i < h → j < h → K i j = K j i := by
    intro i j _ _
    unfold K
    rw [covariance_symm P (X j) (X i)]
    grind
  have hu : sumR (fun i => sumR (fun j => if i < j then K i j else 0) h) h ≤ 0 := by
    apply sumR_nonpos
    intro i hi
    have he : (fun j => if i < j then K i j else 0) =
        (fun j => w i * (if i < j then w j * covariance P (X i) (X j) else 0)) := by
      funext j
      by_cases hij : i < j
      · simp only [ite_eq_left hij, K]
        grind
      · simp [hij]
    rw [he, sumR_scale]
    have hb := Rat.mul_le_mul_of_nonneg_left (hrow i hi) (hw i hi)
    simpa using hb
  have hd : sumR (fun i => K i i) h =
      sumR (fun i => (w i * w i) * variance P (X i)) h := by
    apply sumR_congr
    intro i _
    rw [variance_eq_covariance]
  rw [variance_weighted_matrix]
  change sumR (fun i => sumR (K i) h) h ≤ _
  rw [symmetric_matrix_sum K h hs, hd]
  grind

theorem sumR_append (f : Nat → Rat) (a b : Nat) :
    sumR f (a+b) = sumR f a + sumR (fun j => f (a+j)) b := by
  induction b with
  | zero => simp [sumR] <;> grind
  | succ b ih =>
    rw [show a+(b+1) = (a+b)+1 by omega, sumR, sumR, ih]
    grind

/-- Convert an upper-triangle row to a consecutive positive-gap prefix. -/
theorem upper_row_eq_shift (f : Nat → Rat) (i h : Nat) (hi : i < h) :
    sumR (fun j => if i < j then f j else 0) h =
      sumR (fun t => f (i+t+1)) (h-1-i) := by
  have he : h = (i+1)+(h-1-i) := by omega
  have hsplit := sumR_append (fun j => if i < j then f j else 0) (i+1) (h-1-i)
  rw [← he] at hsplit
  rw [hsplit]
  have hz : sumR (fun j => if i < j then f j else 0) (i+1) = 0 := by
    calc
      _ = sumR (fun _ => (0 : Rat)) (i+1) := by
        apply sumR_congr
        intro j hj
        have hn : ¬ i < j := by omega
        simp [hn]
      _ = 0 := by simp [sumR_const]
  rw [hz]
  simp only [Rat.zero_add]
  apply sumR_congr
  intro t _
  have ht : i < i+1+t := by omega
  rw [ite_eq_left ht]
  congr 1
  omega

theorem variance_le_diagonal_of_tail_rows (P : Law) (X : Nat → Nat → Rat)
    (w : Nat → Rat) (h : Nat)
    (hw : ∀ i, i < h → 0 ≤ w i)
    (hrow : ∀ i, i < h →
      sumR (fun t => w (i+t+1) * covariance P (X i) (X (i+t+1))) (h-1-i) ≤ 0) :
    variance P (weighted X w h) ≤
      sumR (fun i => (w i * w i) * variance P (X i)) h := by
  apply variance_le_diagonal P X w h hw
  intro i hi
  rw [upper_row_eq_shift _ i h hi]
  exact hrow i hi

/-- Indicator variance is exactly mu(1-mu) on the actual outcome support. -/
theorem variance_indicator (P : Law) (f : Nat → Rat)
    (hf : ∀ x, x < P.size → f x = 0 ∨ f x = 1) :
    variance P f = expect P f - expect P f * expect P f := by
  rw [variance_eq_covariance]
  unfold covariance
  have he : expect P (fun x => f x * f x) = expect P f := by
    apply expect_congr
    intro x hx
    rcases hf x hx with hz | ho
    · simp [hz]
    · simp [ho]
  rw [he]

theorem variance_le_indicator_diagonal (P : Law) (X : Nat → Nat → Rat)
    (w : Nat → Rat) (h : Nat)
    (hw : ∀ i, i < h → 0 ≤ w i)
    (hX : ∀ i, i < h → ∀ x, x < P.size → X i x = 0 ∨ X i x = 1)
    (hrow : ∀ i, i < h →
      sumR (fun t => w (i+t+1) * covariance P (X i) (X (i+t+1))) (h-1-i) ≤ 0) :
    variance P (weighted X w h) ≤
      sumR (fun i => (w i * w i) * expect P (X i)) h := by
  have hfirst := variance_le_diagonal_of_tail_rows P X w h hw hrow
  have hsecond : sumR (fun i => (w i * w i) * variance P (X i)) h ≤
      sumR (fun i => (w i * w i) * expect P (X i)) h := by
    apply sumR_le
    intro i hi
    have hv : variance P (X i) ≤ expect P (X i) := by
      rw [variance_indicator P (X i) (hX i hi)]
      have hs := square_nonneg (expect P (X i))
      grind
    exact Rat.mul_le_mul_of_nonneg_left hv (square_nonneg (w i))
  exact Rat.le_trans hfirst hsecond

/-- Unit weights give Var(count) <= E(count) after signed-row certification. -/
theorem count_variance_le_mean (P : Law) (X : Nat → Nat → Rat) (h : Nat)
    (hX : ∀ i, i < h → ∀ x, x < P.size → X i x = 0 ∨ X i x = 1)
    (hrow : ∀ i, i < h →
      sumR (fun t => covariance P (X i) (X (i+t+1))) (h-1-i) ≤ 0) :
    variance P (fun x => sumR (fun i => X i x) h) ≤
      expect P (fun x => sumR (fun i => X i x) h) := by
  have hv := variance_le_indicator_diagonal P X (fun _ => 1) h
    (fun _ _ => by decide) hX (by simpa only [Rat.one_mul] using hrow)
  have hunit : weighted X (fun _ => 1) h = (fun x => sumR (fun i => X i x) h) := by
    funext x
    simp only [weighted, Rat.one_mul]
  rw [hunit] at hv
  simpa only [Rat.one_mul, expect_sum] using hv

def zeroMass (P : Law) (f : Nat → Rat) : Rat :=
  expect P (fun x => if f x = 0 then 1 else 0)

/-- Denominator-free Chebyshev at zero, including the zero-mean boundary. -/
theorem zero_mass_bound (P : Law) (f : Nat → Rat) :
    (expect P f * expect P f) * zeroMass P f ≤ variance P f := by
  have he := expect_le P
    (fun x => (expect P f * expect P f) * (if f x = 0 then 1 else 0))
    (fun x => (f x - expect P f) * (f x - expect P f)) (by
      intro x _
      by_cases hx : f x = 0
      · simp [hx] <;> grind
      · simp only [ite_eq_right hx, Rat.mul_zero]
        exact square_nonneg _)
  rw [expect_scale] at he
  exact he

theorem count_zero_mass_bound (P : Law) (X : Nat → Nat → Rat) (h : Nat)
    (hX : ∀ i, i < h → ∀ x, x < P.size → X i x = 0 ∨ X i x = 1)
    (hrow : ∀ i, i < h →
      sumR (fun t => covariance P (X i) (X (i+t+1))) (h-1-i) ≤ 0) :
    let C := fun x => sumR (fun i => X i x) h
    (expect P C * expect P C) * zeroMass P C ≤ expect P C := by
  exact Rat.le_trans (zero_mass_bound P _) (count_variance_le_mean P X h hX hrow)

/-- Compose the signed divisor certificate with the actual finite covariance.
The exact pair law is the separate arithmetic input; row signs are derived. -/
theorem variance_le_diagonal_of_divisor_kernel (P : Law)
    (X : Nat → Nat → Rat) (w : Nat → Rat) (h : Nat)
    (terms : Nat → List Term)
    (hw : ∀ i, i < h → 0 ≤ w i)
    (hX : ∀ i, i < h → ∀ x, x < P.size → X i x = 0 ∨ X i x = 1)
    (hv : ∀ i, i < h → Valid (terms i))
    (hn : ∀ i, i < h → mass (terms i) = 1)
    (hc : ∀ i j, i < h → j < h → i < j →
      covariance P (X i) (X j) =
        expect P (X i) * expect P (X j) * (kernel (terms i) (j-i) - 1))
    (hd : ∀ j, j+1 < h →
      w (j+1) * expect P (X (j+1)) ≤ w j * expect P (X j)) :
    variance P (weighted X w h) ≤
      sumR (fun i => (w i * w i) * variance P (X i)) h := by
  let mu := fun i => expect P (X i)
  have hmu : ∀ i, i < h → 0 ≤ mu i := by
    intro i hi
    apply expect_nonneg
    intro x hx
    rcases hX i hi x hx with hz | ho
    · simp [hz]
    · rw [ho]
      decide
  let v := fun j => if j < h then w j * mu j else 0
  have hv0 : ∀ j, 0 ≤ v j := by
    intro j
    by_cases hj : j < h
    · simpa [v, hj] using Rat.mul_nonneg (hw j hj) (hmu j hj)
    · simp [v, hj]
  have hvdec : ∀ j, v (j+1) ≤ v j := by
    intro j
    by_cases hj : j+1 < h
    · have hj0 : j < h := by omega
      simpa [v, mu, hj, hj0] using hd j hj
    · change (if j+1 < h then w (j+1) * mu (j+1) else 0) ≤ v j
      rw [ite_eq_right hj]
      exact hv0 j
  apply variance_le_diagonal_of_tail_rows P X w h hw
  intro i hi
  have hsign := normalized_weighted_row_nonpos (terms i) (hv i hi) (hn i hi)
    (fun t => v (i+t+1)) (h-1-i) (hv0 _) (by
      intro t _
      change v (i+(t+1)+1) ≤ v (i+t+1)
      rw [show i+(t+1)+1 = (i+t+1)+1 by omega]
      exact hvdec _)
  have he :
      sumR (fun t => w (i+t+1) * covariance P (X i) (X (i+t+1))) (h-1-i) =
        mu i * sumR (fun t => v (i+t+1) * (kernel (terms i) (t+1) - 1)) (h-1-i) := by
    rw [← sumR_scale]
    apply sumR_congr
    intro t ht
    have hb : i+t+1 < h := by omega
    have hlt : i < i+t+1 := by omega
    have hgap : i+t+1-i = t+1 := by omega
    rw [hc i (i+t+1) hi hb hlt, hgap]
    simp only [v, ite_eq_left hb, mu]
    grind
  rw [he]
  have hm := Rat.mul_le_mul_of_nonneg_left hsign (hmu i hi)
  simpa using hm

/-- Explicit expectation diagonal bound for the adaptive indicator family. -/
theorem variance_le_mean_diagonal_of_divisor_kernel (P : Law)
    (X : Nat → Nat → Rat) (w : Nat → Rat) (h : Nat)
    (terms : Nat → List Term)
    (hw : ∀ i, i < h → 0 ≤ w i)
    (hX : ∀ i, i < h → ∀ x, x < P.size → X i x = 0 ∨ X i x = 1)
    (hv : ∀ i, i < h → Valid (terms i))
    (hn : ∀ i, i < h → mass (terms i) = 1)
    (hc : ∀ i j, i < h → j < h → i < j →
      covariance P (X i) (X j) =
        expect P (X i) * expect P (X j) * (kernel (terms i) (j-i) - 1))
    (hd : ∀ j, j+1 < h →
      w (j+1) * expect P (X (j+1)) ≤ w j * expect P (X j)) :
    variance P (weighted X w h) ≤
      sumR (fun i => (w i * w i) * expect P (X i)) h := by
  have hb := variance_le_diagonal_of_divisor_kernel P X w h terms hw hX hv hn hc hd
  apply Rat.le_trans hb
  apply sumR_le
  intro i hi
  have hv' : variance P (X i) ≤ expect P (X i) := by
    rw [variance_indicator P (X i) (hX i hi)]
    have hs := square_nonneg (expect P (X i))
    grind
  exact Rat.mul_le_mul_of_nonneg_left hv' (square_nonneg (w i))

#print axioms variance_weighted_matrix
#print axioms symmetric_matrix_sum
#print axioms variance_le_diagonal
#print axioms upper_row_eq_shift
#print axioms variance_le_diagonal_of_tail_rows
#print axioms variance_indicator
#print axioms variance_le_indicator_diagonal
#print axioms count_variance_le_mean
#print axioms zero_mass_bound
#print axioms count_zero_mass_bound
#print axioms variance_le_diagonal_of_divisor_kernel
#print axioms variance_le_mean_diagonal_of_divisor_kernel
end Erdos460.SignedSieve.Variance

