import Init
namespace Erdos460Moment
/-- Integer cross-product form of the two-coordinate moment inequality. -/
theorem two_coordinate (a b c d : Int) :
    (a*c+b*d)^2 ≤ (a^2+b^2)*(c^2+d^2) := by
  have h : 0 ≤ (a*d-b*c)*(a*d-b*c) := by
    rcases Int.le_total 0 (a*d-b*c) with h | h
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
  grind [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]
def A (xs : List (Int × Int)) := (xs.map fun x => x.1*x.1).sum
def B (xs : List (Int × Int)) := (xs.map fun x => x.2*x.2).sum
def H (xs : List (Int × Int)) := (xs.map fun x => x.1*x.2).sum

theorem square_nonneg (x : Int) : 0 ≤ x*x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

theorem cross_nonneg (a b : Int) (xs : List (Int × Int)) :
    0 ≤ a*a*B xs + b*b*A xs - 2*a*b*H xs := by
  induction xs with
  | nil => simp [A,B,H]
  | cons x xs ih =>
    have h := square_nonneg (a*x.2-b*x.1)
    simp only [A,B,H,List.map_cons,List.sum_cons] at *
    grind [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]

theorem finite_cs (xs : List (Int × Int)) : H xs * H xs ≤ A xs * B xs := by
  induction xs with
  | nil => simp [A,B,H]
  | cons x xs ih =>
    have h := cross_nonneg x.1 x.2 xs
    simp only [A,B,H,List.map_cons,List.sum_cons] at *
    grind [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]
#print axioms finite_cs
#print axioms cross_nonneg
end Erdos460Moment
