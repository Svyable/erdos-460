import «research».resonance.AllFactors

/-! Exact finite counting bridge for nested one-forbidden-residue tests.
The assignment space is a Cartesian product, implemented by nested sums
over the actual residues 0,...,q-1. No probabilistic independence is assumed.
The final row bound is denominator-free. Transport to a single integer
residue over the common period is a separate CRT bijection obligation. -/

set_option autoImplicit false
set_option warningAsError true

namespace Erdos460.NestedCount
open Erdos460.SignedSieve Erdos460.WheelDefect

def hit (a r : Nat) : Rat := if a = r then 1 else 0

private theorem sum_congr (f g : Nat → Rat) (n : Nat)
    (h : ∀ i, i < n → f i = g i) : sumR f n = sumR g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumR, sumR, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem hit_sum (a n : Nat) :
    sumR (hit a) n = if a < n then 1 else 0 := by
  induction n with
  | zero => simp [sumR]
  | succ n ih =>
    rw [sumR, ih]
    by_cases he : a = n
    · subst a
      simp [hit] <;> grind
    · by_cases hi : a < n
      · have hi' : a < n+1 := by omega
        simp [he, hi, hi', hit] <;> grind
      · have hi' : ¬ a < n+1 := by omega
        simp [he, hi, hi', hit] <;> grind

def pass (q d : Nat) (active : Bool) (r : Nat) : Rat :=
  if active then 1 - hit (d % q) r else 1

def localSingle (q d : Nat) (active : Bool) : Rat :=
  sumR (pass q d active) q

def localJoint (q d e : Nat) (a b : Bool) : Rat :=
  sumR (fun r => pass q d a r * pass q e b r) q

theorem local_single_exact (q d : Nat) (hq : 0 < q) (a : Bool) :
    localSingle q d a = if a then (q : Rat)-1 else (q : Rat) := by
  cases a
  · change sumR (fun _ => (1 : Rat)) q = (q : Rat)
    rw [sumR_const]
    grind
  · change sumR (fun r => (1 : Rat) - hit (d%q) r) q = (q : Rat)-1
    rw [sumR_sub, sumR_const, hit_sum, ite_eq_left (Nat.mod_lt d hq)]
    grind

theorem local_joint_both (q d e : Nat) (hq : 0 < q) :
    localJoint q d e true true =
      if d % q = e % q then (q : Rat)-1 else (q : Rat)-2 := by
  by_cases he : d % q = e % q
  · rw [ite_eq_left he]
    have hf : (fun r => pass q d true r * pass q e true r) =
        (fun r => 1 - hit (d%q) r) := by
      funext r
      by_cases h : d%q = r
      · simp only [pass, ← he, hit, ite_eq_left h]
        grind
      · simp only [pass, ← he, hit, ite_eq_right h]
        grind
    unfold localJoint
    rw [hf, sumR_sub, sumR_const, hit_sum, ite_eq_left (Nat.mod_lt d hq)]
    grind
  · rw [ite_eq_right he]
    have hf : (fun r => pass q d true r * pass q e true r) =
        (fun r => (1 - hit (d%q) r) - hit (e%q) r) := by
      funext r
      by_cases hd : d%q = r <;> by_cases hh : e%q = r
      · exact False.elim (he (hd.trans hh.symm))
      · simp only [pass, hit, ite_eq_left hd, ite_eq_right hh]
        grind
      · simp only [pass, hit, ite_eq_right hd, ite_eq_left hh]
        grind
      · simp only [pass, hit, ite_eq_right hd, ite_eq_right hh]
        grind
    unfold localJoint
    rw [hf, sumR_sub, sumR_sub, sumR_const, hit_sum, hit_sum,
      ite_eq_left (Nat.mod_lt d hq), ite_eq_left (Nat.mod_lt e hq)]
    grind

theorem local_joint_left_inactive (q d e : Nat) (b : Bool) :
    localJoint q d e false b = localSingle q e b := by
  unfold localJoint localSingle
  apply sum_congr
  intro r _
  simp [pass] <;> grind

/-- Exact congruence of the two forbidden classes, expressed by the gap. -/
theorem residue_shift_iff (q d h : Nat) :
    d % q = (d+h) % q ↔ q ∣ h := by
  constructor
  · intro he
    obtain ⟨k,l,he⟩ := Nat.mod_eq_mod_iff.mp he
    have hh : k*q = h+l*q := by omega
    have hd : q ∣ h+l*q := hh ▸ Nat.dvd_mul_left q k
    exact (Nat.dvd_add_iff_left (Nat.dvd_mul_left q l)).mpr hd
  · intro hd
    obtain ⟨k,hk⟩ := hd
    apply Nat.mod_eq_mod_iff.mpr
    refine ⟨k,0,?_⟩
    rw [Nat.mul_comm k q, ← hk] <;> omega

theorem local_nested_law (q d h : Nat) (hq : 2 ≤ q) (a b : Bool)
    (hn : a = true → b = true) :
    (q : Rat) * localJoint q d (d+h) a b *
        (if a then ((q : Rat)-1)*((q : Rat)-1) else 1) =
      localSingle q d a * localSingle q (d+h) b *
        (if a then wheelPair q h else 1) := by
  have hp : 0 < q := by omega
  cases a
  · rw [local_joint_left_inactive, local_single_exact q d hp false]
    simp
  · have hb : b = true := hn rfl
    subst b
    rw [local_joint_both q d (d+h) hp,
      local_single_exact q d hp true, local_single_exact q (d+h) hp true]
    by_cases hd : q ∣ h
    · have he := (residue_shift_iff q d h).mpr hd
      simp [he, wheelPair, hd] <;> grind
    · have he : d % q ≠ (d+h) % q := fun he => hd ((residue_shift_iff q d h).mp he)
      simp [he, wheelPair, hd] <;> grind

/-- Literal nested sum over the Cartesian residue assignments. -/
def singleCount : List Nat → (Nat → Bool) → Nat → Rat
  | [], _, _ => 1
  | q :: qs, A, d => sumR (fun r => singleCount qs A d * pass q d (A q) r) q

def jointCount : List Nat → (Nat → Bool) → (Nat → Bool) → Nat → Nat → Rat
  | [], _, _, _, _ => 1
  | q :: qs, A, B, d, e =>
    sumR (fun r => jointCount qs A B d e * (pass q d (A q) r * pass q e (B q) r)) q

theorem single_cons (q : Nat) (qs : List Nat) (A : Nat → Bool) (d : Nat) :
    singleCount (q::qs) A d = singleCount qs A d * localSingle q d (A q) := by
  rw [singleCount, sumR_scale] <;> rfl

theorem joint_cons (q : Nat) (qs : List Nat) (A B : Nat → Bool) (d e : Nat) :
    jointCount (q::qs) A B d e =
      jointCount qs A B d e * localJoint q d e (A q) (B q) := by
  rw [jointCount, sumR_scale] <;> rfl

/-- Exact denominator-cleared pair law for nested tests on the product space.
It counts both marginals and the joint event rather than assuming a covariance. -/
theorem nested_count_transport (qs : List Nat) (hq : ∀ q ∈ qs, 2 ≤ q)
    (A B : Nat → Bool) (hn : ∀ q ∈ qs, A q = true → B q = true)
    (d h : Nat) :
    (wheelPeriod qs : Rat) * jointCount qs A B d (d+h) *
        marginalSquare (qs.filter A) =
      singleCount qs A d * singleCount qs B (d+h) *
        pairProduct (qs.filter A) h := by
  induction qs with
  | nil => simp [wheelPeriod, jointCount, singleCount, marginalSquare, pairProduct] <;> grind
  | cons q qs ih =>
    have ht := ih (fun r hr => hq r (by simp [hr]))
      (fun r hr => hn r (by simp [hr]))
    have hl := local_nested_law q d h (hq q (by simp)) (A q) (B q)
      (hn q (by simp))
    rw [wheelPeriod, Rat.natCast_mul, joint_cons, single_cons, single_cons]
    cases ha : A q
    · rw [List.filter_cons_of_neg (show ¬ A q = true by simp [ha])]
      simp at hl
      have hh := congrArg (fun z : Rat => z * ((wheelPeriod qs : Rat) *
        jointCount qs A B d (d+h) * marginalSquare (qs.filter A))) hl
      rw [ht] at hh
      grind
    · rw [List.filter_cons_of_pos (show A q = true by exact ha)]
      simp at hl
      simp only [marginalSquare, pairProduct]
      have hh := congrArg (fun z : Rat => z * ((wheelPeriod qs : Rat) *
        jointCount qs A B d (d+h) * marginalSquare (qs.filter A))) hl
      rw [ht] at hh
      grind

theorem period_filter_dvd (qs : List Nat) (A : Nat → Bool) :
    wheelPeriod (qs.filter A) ∣ wheelPeriod qs := by
  induction qs with
  | nil => exact Nat.dvd_refl 1
  | cons q qs ih =>
    cases ha : A q
    · simp only [List.filter_cons, ha, Bool.false_eq_true, ite_false, wheelPeriod]
      exact Nat.dvd_mul_left_of_dvd ih q
    · simp only [List.filter_cons, ha, wheelPeriod]
      exact Nat.mul_dvd_mul (Nat.dvd_refl q) ih

theorem separated_filter (qs : List Nat) (A : Nat → Bool) (hs : Separated qs) :
    Separated (qs.filter A) := by
  induction qs with
  | nil => trivial
  | cons q qs ih =>
    cases ha : A q
    · simp only [List.filter_cons, ha, Bool.false_eq_true, ite_false]
      exact ih hs.2.2
    · simp only [List.filter_cons, ha, Separated]
      refine ⟨hs.1, ?_, ih hs.2.2⟩
      have hd := Nat.gcd_dvd_gcd_of_dvd_right q (period_filter_dvd qs A)
      exact Nat.eq_one_of_dvd_one (hs.2.1 ▸ hd)

/-- Each actual marginal count is nonnegative. -/
theorem single_count_nonneg (qs : List Nat) (hq : ∀ q ∈ qs, 2 ≤ q)
    (A : Nat → Bool) (d : Nat) : 0 ≤ singleCount qs A d := by
  induction qs with
  | nil => change (0 : Rat) ≤ 1; decide
  | cons q qs ih =>
    rw [single_cons, local_single_exact q d (by have h := hq q (by simp); omega)]
    have hr : (2 : Rat) ≤ (q : Rat) := Rat.natCast_le_natCast.mpr (hq q (by simp))
    have ht := ih (fun r hr => hq r (by simp [hr]))
    apply Rat.mul_nonneg ht
    split <;> grind

theorem marginal_square_pos (qs : List Nat) (hq : ∀ q ∈ qs, 2 ≤ q) :
    0 < marginalSquare qs := by
  induction qs with
  | nil => decide
  | cons q qs ih =>
    have hr : (2 : Rat) ≤ (q : Rat) := Rat.natCast_le_natCast.mpr (hq q (by simp))
    exact Rat.mul_pos (Rat.mul_pos (by grind) (by grind))
      (ih (fun r hr => hq r (by simp [hr])))

/-- Weighted nested row inequality for actual product-assignment counts.
The effective weight includes the later actual marginal count. All
arithmetic pair identities and the signed prefix sign are discharged;
only the finite effective-weight monotonicity is assumed. -/
theorem nested_count_row_le (qs : List Nat) (hs : Separated qs)
    (A : Nat → Bool) (B : Nat → Nat → Bool) (d H : Nat)
    (b : Nat → Rat)
    (hn : ∀ i, i < H → ∀ q ∈ qs, A q = true → B i q = true)
    (hw : 0 ≤ b H * singleCount qs (B H) (d+H+1))
    (hd : ∀ i, i < H →
      b (i+1) * singleCount qs (B (i+1)) (d+(i+1)+1) ≤
        b i * singleCount qs (B i) (d+i+1)) :
    (wheelPeriod qs : Rat) *
        sumR (fun i => b i * jointCount qs A (B i) d (d+i+1)) H ≤
      singleCount qs A d *
        sumR (fun i => b i * singleCount qs (B i) (d+i+1)) H := by
  let active := qs.filter A
  let w := fun i => b i * singleCount qs (B i) (d+i+1)
  let S := singleCount qs A d
  let M := marginalSquare active
  let P : Rat := wheelPeriod qs
  have hq := separated_ge_two qs hs
  have ha := separated_filter qs A hs
  have hM : 0 < M := marginal_square_pos active (separated_ge_two active ha)
  have hS : 0 ≤ S := single_count_nonneg qs hq A d
  have hbound := wheel_weighted_le active ha w H hw hd
  have hsbound := Rat.mul_le_mul_of_nonneg_left hbound hS
  have he :
      (P * sumR (fun i => b i * jointCount qs A (B i) d (d+i+1)) H) * M =
        S * sumR (fun i => w i * pairProduct active (i+1)) H := by
    have hscale : (P * sumR (fun i => b i * jointCount qs A (B i) d (d+i+1)) H) * M =
        (P*M) * sumR (fun i => b i * jointCount qs A (B i) d (d+i+1)) H := by grind
    rw [hscale, ← sumR_scale, ← sumR_scale]
    apply sum_congr
    intro i hi
    have hj := nested_count_transport qs hq A (B i) (hn i hi) d (i+1)
    rw [show d+(i+1) = d+i+1 by omega] at hj
    change (P*M) * (b i * jointCount qs A (B i) d (d+i+1)) =
      S * (w i * pairProduct active (i+1))
    dsimp only [P, M, S, w, active]
    have hh := congrArg (fun z : Rat => b i * z) hj
    grind
  rw [← he] at hsbound
  apply Rat.le_of_mul_le_mul_right _ hM
  change (P * sumR (fun i => b i * jointCount qs A (B i) d (d+i+1)) H) * M ≤
    (S * sumR w H) * M
  change (P * sumR (fun i => b i * jointCount qs A (B i) d (d+i+1)) H) * M ≤
    S * (M * sumR w H) at hsbound
  grind

#print axioms hit_sum
#print axioms local_single_exact
#print axioms local_joint_both
#print axioms residue_shift_iff
#print axioms local_nested_law
#print axioms nested_count_transport
#print axioms separated_filter
#print axioms nested_count_row_le

end Erdos460.NestedCount
