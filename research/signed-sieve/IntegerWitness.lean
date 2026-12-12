import Lean

set_option autoImplicit false
set_option warningAsError true

namespace Erdos460.IntegerWitness

/-- Nonnegative on integers, but negative between its consecutive integer roots. -/
def rootDefect (k w : Int) : Int := (w - k) * (w - k - 1)

def outcomeCount : List Int → Int
  | [] => 0
  | _ :: ws => 1 + outcomeCount ws

def zeroCount : List Int → Int
  | [] => 0
  | w :: ws => (if w = 0 then 1 else 0) + zeroCount ws

def firstMoment : List Int → Int
  | [] => 0
  | w :: ws => w + firstMoment ws

def secondMoment : List Int → Int
  | [] => 0
  | w :: ws => w * w + secondMoment ws

def defectSum (k : Int) : List Int → Int
  | [] => 0
  | w :: ws => rootDefect k w + defectSum k ws

theorem rootDefect_nonneg (k w : Int) :
    0 ≤ rootDefect k w := by
  unfold rootDefect
  by_cases h : w ≤ k
  · have h₁ : 0 ≤ k - w := by omega
    have h₂ : 0 ≤ k + 1 - w := by omega
    have hp := Int.mul_nonneg h₁ h₂
    have he :
        (w - k) * (w - k - 1) =
          (k - w) * (k + 1 - w) := by grind
    rw [he]
    exact hp
  · apply Int.mul_nonneg <;> omega

theorem rootDefect_at_zero (k : Int) :
    rootDefect k 0 = k * (k + 1) := by
  unfold rootDefect
  grind

theorem rootDefect_expansion (k w : Int) :
    rootDefect k w =
      w * w - (2 * k + 1) * w + k * (k + 1) := by
  unfold rootDefect
  grind

theorem defectSum_nonneg (k : Int) (ws : List Int) :
    0 ≤ defectSum k ws := by
  induction ws with
  | nil => simp [defectSum]
  | cons w ws ih =>
    have hw := rootDefect_nonneg k w
    simp only [defectSum]
    omega

/-- Raw moments: no division or probability-space identification is needed. -/
theorem defectSum_eq_moments (k : Int) (ws : List Int) :
    defectSum k ws =
      secondMoment ws - (2 * k + 1) * firstMoment ws +
        outcomeCount ws * k * (k + 1) := by
  induction ws with
  | nil => simp [defectSum, secondMoment, firstMoment, outcomeCount]
  | cons w ws ih =>
    have hw := rootDefect_expansion k w
    simp only [defectSum, secondMoment, firstMoment, outcomeCount]
    grind

/-- Each zero costs k(k+1); every other integer outcome has nonnegative cost.
The outcomes need not themselves be nonnegative. -/
theorem zero_count_budget (k : Int) (ws : List Int) :
    zeroCount ws * k * (k + 1) ≤ defectSum k ws := by
  induction ws with
  | nil => simp [zeroCount, defectSum]
  | cons w ws ih =>
    by_cases hw : w = 0
    · subst w
      have hz := rootDefect_at_zero k
      simp only [zeroCount, defectSum, ite_eq_left rfl]
      grind
    · have hn := rootDefect_nonneg k w
      simp only [zeroCount, defectSum, ite_eq_right hw]
      grind

theorem defect_of_mem_le (k w : Int) (ws : List Int)
    (hw : w ∈ ws) : rootDefect k w ≤ defectSum k ws := by
  induction ws with
  | nil => simp at hw
  | cons x xs ih =>
    have hx := rootDefect_nonneg k x
    have ht := defectSum_nonneg k xs
    simp only [List.mem_cons] at hw
    simp only [defectSum]
    rcases hw with h | h
    · subst w
      omega
    · have htail := ih h
      omega

/-- A strict integer moment certificate excludes zero at every outcome.
At k=0 or -1 the premise is impossible; useful applications take k≥1. -/
theorem zero_free_of_moment_certificate (k : Int) (ws : List Int)
    (hcert :
      secondMoment ws - (2 * k + 1) * firstMoment ws +
        outcomeCount ws * k * (k + 1) < k * (k + 1)) :
    0 ∉ ws := by
  intro hz
  have h := defect_of_mem_le k 0 ws hz
  rw [rootDefect_at_zero, defectSum_eq_moments] at h
  omega

/-- Zero defect pins every integer outcome to the two consecutive roots. -/
theorem two_root_support (k : Int) (ws : List Int)
    (hzero : defectSum k ws = 0) :
    ∀ w ∈ ws, w = k ∨ w = k + 1 := by
  intro w hw
  have hlo := rootDefect_nonneg k w
  have hhi := defect_of_mem_le k w ws hw
  have hz : rootDefect k w = 0 := by omega
  unfold rootDefect at hz
  have hs := Int.mul_eq_zero.mp hz
  rcases hs with h | h <;> omega

example :
    secondMoment [1, 2, 1, 2] - 3 * firstMoment [1, 2, 1, 2] +
      outcomeCount [1, 2, 1, 2] * 2 = 0 := by decide

example : 0 ∉ ([1, 2, 1, 2] : List Int) := by
  apply zero_free_of_moment_certificate 1
  decide

-- Sharp boundary: replacing < by ≤ admits this zero.
example : defectSum 1 [0, 1, 2] = 2 ∧ 0 ∈ ([0, 1, 2] : List Int) := by decide

-- Integrality falsifier, denominator-cleared: one value 0 and eight
-- values 3/2 have sum (W-1)(W-2)=0 despite a zero. After scaling,
-- the two roots become 2 and 4, with the integer 3 between them.
example :
    firstMoment
      ((0 :: List.replicate 8 3).map
        (fun w : Int => (w - 2) * (w - 4))) = 0 ∧
      0 ∈ (0 :: List.replicate 8 3 : List Int) := by decide

#print axioms rootDefect_nonneg
#print axioms defectSum_eq_moments
#print axioms zero_count_budget
#print axioms zero_free_of_moment_certificate
#print axioms two_root_support

end Erdos460.IntegerWitness

