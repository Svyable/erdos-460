import «research».resonance.Resonance

/-! All-factor exact defect and arithmetic wheel transport.
The overlap correction is retained for every list of divisor kernels.
The disjoint-period wheel result uses the actual one-forbidden-residue
pair numerator, with no normalization divisions in its statement. -/

set_option autoImplicit false
set_option warningAsError true

namespace Erdos460.WheelDefect
open Erdos460.SignedSieve Erdos460.Resonance

/-- Flatten any finite list of finite divisor mixtures. Empty product is one. -/
def flatten : List (List Term) → List Term
  | [] => [⟨1, 1⟩]
  | xs :: xss => productTerms xs (flatten xss)

def factorKernel : List (List Term) → Nat → Rat
  | [], _ => 1
  | xs :: xss, d => kernel xs d * factorKernel xss d

theorem kernel_flatten (xss : List (List Term)) (d : Nat) :
    kernel (flatten xss) d = factorKernel xss d := by
  induction xss with
  | nil => simp [flatten, factorKernel, kernel] <;> grind
  | cons xs xss ih =>
    simp only [flatten, kernel_productTerms, factorKernel, ih]

theorem valid_flatten (xss : List (List Term))
    (hv : ∀ xs ∈ xss, Valid xs) : Valid (flatten xss) := by
  induction xss with
  | nil =>
    intro t ht
    simp only [flatten, List.mem_cons, List.not_mem_nil, or_false] at ht
    subst t
    exact ⟨by decide, by decide⟩
  | cons xs xss ih =>
    exact valid_productTerms xs (flatten xss) (hv xs (by simp))
      (ih (fun ys hy => hv ys (by simp [hy])))

def weightedDefect (ts : List Term) (w : Nat → Rat) (H : Nat) : Rat :=
  w H * defect ts H +
    sumR (fun i => (w i - w (i+1)) * defect ts (i+1)) H

/-- Exact Abel correction, not only a one-sided bound. -/
theorem weighted_prefix_exact (ts : List Term) (hv : Valid ts)
    (w : Nat → Rat) (H : Nat) :
    sumR (fun i => w i * kernel ts (i+1)) H =
      mass ts * sumR w H - weightedDefect ts w H := by
  have hp (k : Nat) :
      sumR (fun i => kernel ts (i+1) - mass ts) k = -defect ts k := by
    rw [sumR_sub, kernel_prefix_exact ts hv k, sumR_const]
    grind
  have ha := abel_identity (fun i => kernel ts (i+1) - mass ts) w H
  simp only [hp] at ha
  have he : (fun i => w i * (kernel ts (i+1) - mass ts)) =
      (fun i => w i * kernel ts (i+1) - mass ts * w i) := by
    funext i
    grind
  rw [he, sumR_sub, sumR_scale] at ha
  have hneg : (fun i => (w i - w (i+1)) * -defect ts (i+1)) =
      (fun i => (-1 : Rat) * ((w i - w (i+1)) * defect ts (i+1))) := by
    funext i
    grind
  rw [hneg, sumR_scale] at ha
  unfold weightedDefect
  grind

private theorem sum_nonneg (f : Nat → Rat) (n : Nat)
    (hf : ∀ i, i < n → 0 ≤ f i) : 0 ≤ sumR f n := by
  induction n with
  | zero => simp [sumR]
  | succ n ih =>
    have h := ih (fun i hi => hf i (by omega))
    have hlast := hf n (by omega)
    simp only [sumR]
    grind

theorem weighted_defect_nonneg (ts : List Term) (hv : Valid ts)
    (w : Nat → Rat) (H : Nat) (hw : 0 ≤ w H)
    (hd : ∀ i, i < H → w (i+1) ≤ w i) :
    0 ≤ weightedDefect ts w H := by
  have hlast := Rat.mul_nonneg hw (defect_nonneg ts hv H)
  have hsum : 0 ≤ sumR (fun i => (w i - w (i+1)) * defect ts (i+1)) H := by
    apply sum_nonneg
    intro i hi
    exact Rat.mul_nonneg (show 0 ≤ w i - w (i+1) by have h := hd i hi; grind)
      (defect_nonneg ts hv (i+1))
  unfold weightedDefect
  grind

/-- The arbitrary-factor weighted identity includes all shared-modulus effects. -/
theorem all_factor_weighted_exact (xss : List (List Term))
    (hv : ∀ xs ∈ xss, Valid xs) (w : Nat → Rat) (H : Nat) :
    sumR (fun i => w i * factorKernel xss (i+1)) H =
      mass (flatten xss) * sumR w H - weightedDefect (flatten xss) w H := by
  simpa only [kernel_flatten] using
    weighted_prefix_exact (flatten xss) (valid_flatten xss hv) w H

theorem all_factor_weighted_le (xss : List (List Term))
    (hv : ∀ xs ∈ xss, Valid xs) (w : Nat → Rat) (H : Nat)
    (hw : 0 ≤ w H) (hd : ∀ i, i < H → w (i+1) ≤ w i) :
    sumR (fun i => w i * factorKernel xss (i+1)) H ≤
      mass (flatten xss) * sumR w H := by
  rw [all_factor_weighted_exact xss hv]
  have h := weighted_defect_nonneg (flatten xss) (valid_flatten xss hv) w H hw hd
  grind

/-- Support of a divisor mixture lies inside the divisors of its period. -/
def Supported (ts : List Term) (M : Nat) : Prop :=
  ∀ t ∈ ts, t.modulus ∣ M

theorem supported_productWith (t : Term) (ys : List Term) (M N : Nat)
    (ht : t.modulus ∣ M) (hy : Supported ys N) :
    Supported (productWith t ys) (M*N) := by
  induction ys with
  | nil =>
    intro u hu
    simp [productWith] at hu
  | cons u us ih =>
    have hu := hy u (by simp)
    have hus : Supported us N := fun v hv => hy v (by simp [hv])
    intro v hv
    simp only [productWith, List.mem_cons] at hv
    rcases hv with he | hm
    · subst v
      exact Nat.lcm_dvd (Nat.dvd_mul_right_of_dvd ht N) (Nat.dvd_mul_left_of_dvd hu M)
    · exact ih hus v hm

theorem supported_product (xs ys : List Term) (M N : Nat)
    (hx : Supported xs M) (hy : Supported ys N) :
    Supported (productTerms xs ys) (M*N) := by
  induction xs with
  | nil =>
    intro v hv
    simp [productTerms] at hv
  | cons t ts ih =>
    intro v hv
    simp only [productTerms, List.mem_append] at hv
    rcases hv with hm | hm
    · exact supported_productWith t ys M N (hx t (by simp)) hy v hm
    · exact ih (fun u hu => hx u (by simp [hu])) v hm

private theorem mass_pair_coprime (t u : Term)
    (h : Nat.gcd t.modulus u.modulus = 1) :
    t.coefficient * u.coefficient / (Nat.lcm t.modulus u.modulus : Rat) =
      (t.coefficient / (t.modulus : Rat)) * (u.coefficient / (u.modulus : Rat)) := by
  have hl : Nat.lcm t.modulus u.modulus = t.modulus * u.modulus :=
    Nat.lcm_eq_mul_iff.mpr (Or.inr (Or.inr h))
  rw [hl, Rat.natCast_mul, Rat.div_def, Rat.inv_mul_rev]
  simp only [Rat.div_def]
  grind

theorem mass_row_coprime (t : Term) (ys : List Term)
    (h : ∀ u ∈ ys, Nat.gcd t.modulus u.modulus = 1) :
    lcmMassRow t ys = (t.coefficient / (t.modulus : Rat)) * mass ys := by
  induction ys with
  | nil => simp [lcmMassRow, mass]
  | cons u us ih =>
    simp only [lcmMassRow, mass, mass_pair_coprime t u (h u (by simp)),
      ih (fun v hv => h v (by simp [hv]))]
    grind

theorem mass_product_coprime (xs ys : List Term) (M N : Nat)
    (hx : Supported xs M) (hy : Supported ys N) (hc : Nat.gcd M N = 1) :
    mass (productTerms xs ys) = mass xs * mass ys := by
  rw [mass_productTerms]
  induction xs with
  | nil => simp [lcmMass, mass]
  | cons t ts ih =>
    have ht : ∀ u ∈ ys, Nat.gcd t.modulus u.modulus = 1 := by
      intro u hu
      have h1 := Nat.gcd_dvd_gcd_of_dvd_left u.modulus (hx t (by simp))
      have h2 := Nat.gcd_dvd_gcd_of_dvd_right M (hy u hu)
      exact Nat.eq_one_of_dvd_one (hc ▸ Nat.dvd_trans h1 h2)
    simp only [lcmMass, mass, mass_row_coprime t ys ht,
      ih (fun u hu => hx u (by simp [hu]))]
    grind

/-- Unnormalized local pair factor: q times the count of residues avoiding
one or two distinct forbidden classes. It is integral even for q=2. -/
def wheelTerms (q : Nat) : List Term :=
  [⟨1, (q : Rat) * ((q : Rat)-2)⟩, ⟨q, (q : Rat)⟩]

def wheelPair (q d : Nat) : Rat :=
  (q : Rat) * (if q ∣ d then (q : Rat)-1 else (q : Rat)-2)

theorem wheel_kernel (q d : Nat) :
    kernel (wheelTerms q) d = wheelPair q d := by
  by_cases h : q ∣ d <;>
    simp [wheelTerms, wheelPair, kernel, h] <;> grind

theorem wheel_valid (q : Nat) (hq : 2 ≤ q) : Valid (wheelTerms q) := by
  have hqR : (2 : Rat) ≤ (q : Rat) :=
    Rat.natCast_le_natCast.mpr hq
  intro t ht
  simp only [wheelTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with h | h
  · subst t
    exact ⟨Nat.zero_lt_succ 0, Rat.mul_nonneg Rat.natCast_nonneg (by grind)⟩
  · subst t
    exact ⟨show 0 < q by omega, Rat.natCast_nonneg⟩

theorem wheel_supported (q : Nat) : Supported (wheelTerms q) q := by
  intro t ht
  simp only [wheelTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with h | h
  · subst t
    exact Nat.one_dvd q
  · subst t
    exact Nat.dvd_refl q

theorem wheel_mass (q : Nat) (hq : 2 ≤ q) :
    mass (wheelTerms q) = ((q : Rat)-1)*((q : Rat)-1) := by
  have hn : (q : Rat) ≠ 0 := by
    intro h
    have hh := Rat.natCast_eq_zero_iff.mp h
    omega
  have hdiv : (q : Rat) / (q : Rat) = 1 := by
    have h := Rat.div_mul_cancel (a := (q : Rat)) hn
    grind
  simp only [wheelTerms, mass]
  have hone : (q : Rat) * ((q : Rat)-2) / (1 : Rat) =
      (q : Rat) * ((q : Rat)-2) := by
    have h := Rat.div_mul_cancel (a := (q : Rat) * ((q : Rat)-2))
      (show (1 : Rat) ≠ 0 by decide)
    grind
  rw [hdiv]
  change (q : Rat) * ((q : Rat)-2) / (1 : Rat) + (1+0) = _
  rw [hone]
  grind

def wheelPeriod : List Nat → Nat
  | [] => 1
  | q :: qs => q * wheelPeriod qs

/-- Recursive pairwise coprime period condition. No primality needed. -/
def Separated : List Nat → Prop
  | [] => True
  | q :: qs => 2 ≤ q ∧ Nat.gcd q (wheelPeriod qs) = 1 ∧ Separated qs

def wheelMixture (qs : List Nat) : List Term :=
  flatten (qs.map wheelTerms)

def pairProduct : List Nat → Nat → Rat
  | [], _ => 1
  | q :: qs, d => wheelPair q d * pairProduct qs d

def marginalSquare : List Nat → Rat
  | [] => 1
  | q :: qs => (((q : Rat)-1)*((q : Rat)-1)) * marginalSquare qs

theorem wheel_mixture_kernel (qs : List Nat) (d : Nat) :
    kernel (wheelMixture qs) d = pairProduct qs d := by
  unfold wheelMixture
  rw [kernel_flatten]
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.map_cons, factorKernel, wheel_kernel, pairProduct, ih]

theorem wheel_mixture_support (qs : List Nat) :
    Supported (wheelMixture qs) (wheelPeriod qs) := by
  induction qs with
  | nil =>
    intro t ht
    simp only [wheelMixture, List.map_nil, flatten, List.mem_cons,
      List.not_mem_nil, or_false] at ht
    subst t
    exact Nat.dvd_refl 1
  | cons q qs ih =>
    exact supported_product (wheelTerms q) (wheelMixture qs) q (wheelPeriod qs)
      (wheel_supported q) ih

theorem wheel_mixture_valid (qs : List Nat) (hq : ∀ q ∈ qs, 2 ≤ q) :
    Valid (wheelMixture qs) := by
  apply valid_flatten
  intro xs hx
  rcases List.mem_map.mp hx with ⟨q, hmem, rfl⟩
  exact wheel_valid q (hq q hmem)

theorem separated_ge_two (qs : List Nat) (hs : Separated qs) :
    ∀ q ∈ qs, 2 ≤ q := by
  induction qs with
  | nil =>
    intro q hq
    simp at hq
  | cons q qs ih =>
    intro r hr
    simp only [List.mem_cons] at hr
    rcases hr with he | hm
    · subst r
      exact hs.1
    · exact ih hs.2.2 r hm

theorem wheel_mixture_mass (qs : List Nat) (hs : Separated qs) :
    mass (wheelMixture qs) = marginalSquare qs := by
  induction qs with
  | nil => simp [wheelMixture, flatten, mass, marginalSquare] <;> grind
  | cons q qs ih =>
    change mass (productTerms (wheelTerms q) (wheelMixture qs)) = _
    rw [mass_product_coprime _ _ q (wheelPeriod qs) (wheel_supported q)
      (wheel_mixture_support qs) hs.2.1, wheel_mass q hs.1, ih hs.2.2] <;> rfl

/-- Exact signed row for pairwise coprime wheel factors: the diagonal-scale
product is corrected by the full nonnegative weighted modular defect. -/
theorem wheel_weighted_exact (qs : List Nat) (hs : Separated qs)
    (w : Nat → Rat) (H : Nat) :
    sumR (fun i => w i * pairProduct qs (i+1)) H =
      marginalSquare qs * sumR w H - weightedDefect (wheelMixture qs) w H := by
  have h := weighted_prefix_exact (wheelMixture qs)
    (wheel_mixture_valid qs (separated_ge_two qs hs)) w H
  simpa only [wheel_mixture_kernel, wheel_mixture_mass qs hs] using h

/-- Unconditional finite wheel inequality; no input covariance sign. -/
theorem wheel_weighted_le (qs : List Nat) (hs : Separated qs)
    (w : Nat → Rat) (H : Nat) (hw : 0 ≤ w H)
    (hd : ∀ i, i < H → w (i+1) ≤ w i) :
    sumR (fun i => w i * pairProduct qs (i+1)) H ≤
      marginalSquare qs * sumR w H := by
  rw [wheel_weighted_exact qs hs]
  have hh := weighted_defect_nonneg (wheelMixture qs)
    (wheel_mixture_valid qs (separated_ge_two qs hs)) w H hw hd
  grind

/-- Pairwise coprimality cannot be omitted in the factorized diagonal scale. -/
theorem repeated_two_falsifier :
    marginalSquare [2,2] = 1 ∧
      2 < sumR (fun i => pairProduct [2,2] (i+1)) 2 := by
  simp [marginalSquare, sumR, pairProduct, wheelPair] <;> decide +kernel

#print axioms kernel_flatten
#print axioms valid_flatten
#print axioms weighted_prefix_exact
#print axioms weighted_defect_nonneg
#print axioms all_factor_weighted_exact
#print axioms all_factor_weighted_le
#print axioms mass_product_coprime
#print axioms wheel_kernel
#print axioms wheel_mass
#print axioms wheel_mixture_mass
#print axioms wheel_weighted_exact
#print axioms wheel_weighted_le
#print axioms repeated_two_falsifier

end Erdos460.WheelDefect
