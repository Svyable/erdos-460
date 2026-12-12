import Init
namespace Erdos460Weighted
structure Row where
  w : Int
  h : Int
  m : Int
  hw : 0 < w
  exactMoment : h*h = w*m

def W (xs : List Row) := (xs.map Row.w).sum
def H (xs : List Row) := (xs.map Row.h).sum
def M (xs : List Row) := (xs.map Row.m).sum

theorem square_nonneg (x : Int) : 0 ≤ x*x := by
  rcases (Int.le_total 0 x) with h | h
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by grind
    have hh := Int.mul_nonneg hn hn
    grind

theorem cross (a b : Row) : 2*a.h*b.h ≤ a.w*b.m+b.w*a.m := by
  have h := square_nonneg (a.w*b.h-b.w*a.h)
  have ha := a.exactMoment
  have hb := b.exactMoment
  apply Int.le_of_mul_le_mul_left _ (Int.mul_pos a.hw b.hw)
  have he : (a.w*b.h-b.w*a.h)*(a.w*b.h-b.w*a.h) =
      a.w*b.w*(a.w*b.m+b.w*a.m) - a.w*b.w*(2*a.h*b.h) := by
    calc
      _ = a.w*a.w*(b.h*b.h)+b.w*b.w*(a.h*a.h)-2*a.w*b.w*a.h*b.h := by grind
      _ = _ := by rw [ha,hb]; grind
  omega
theorem cross_sum (a : Row) (xs : List Row) :
    2*a.h*H xs ≤ a.w*M xs+W xs*a.m := by
  induction xs with
  | nil => simp [W,H,M]
  | cons b xs ih =>
    have hc := cross a b
    simp only [W,H,M,List.map_cons,List.sum_cons] at *
    grind [Int.mul_add, Int.add_mul]

theorem weighted_cs (xs : List Row) : H xs * H xs ≤ W xs * M xs := by
  induction xs with
  | nil => simp [W,H,M]
  | cons a xs ih =>
    have hc := cross_sum a xs
    have ha := a.exactMoment
    simp only [W,H,M,List.map_cons,List.sum_cons] at *
    grind [Int.mul_add, Int.add_mul]
/-- Bounded cost forces concentration of the witness moment. -/
theorem concentration (xs : List Row) (C L : Int)
    (hc : W xs ≤ C) (hm : 0 ≤ M xs) (hl : 0 ≤ L) (hh : L ≤ H xs) :
    L*L ≤ C*M xs := by
  have hH : 0 ≤ H xs := by omega
  have h1 := Int.mul_le_mul_of_nonneg_left hh hl
  have h2 := Int.mul_le_mul_of_nonneg_left hh hH
  have h3 := Int.mul_le_mul_of_nonneg_left hc hm
  have h4 := weighted_cs xs
  rw [Int.mul_comm (M xs) (W xs), Int.mul_comm (M xs) C] at h3
  rw [Int.mul_comm (H xs) L] at h2
  omega
#print axioms concentration
#print axioms weighted_cs
#print axioms cross_sum
end Erdos460Weighted
