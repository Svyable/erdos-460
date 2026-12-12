import Init
namespace Erdos460Shift
/-- Shifting positive offsets by one loses at most a factor two. -/
theorem reciprocal_shift (a : Nat) (ha : 0 < a) :
    (1 : Rat)/(a : Rat) ≤ 2*(1/( (a : Rat)+1)) := by
  let x : Rat := a
  have hx : 0 < x := Rat.natCast_pos.mpr ha
  have hy : 0 < x+1 := by grind
  have hx1 : 1 ≤ x := Rat.natCast_le_natCast.mpr (show 1 ≤ a by omega)
  have h1 := Rat.div_mul_cancel (a := 1) (Rat.ne_of_gt hx)
  have h2 := Rat.div_mul_cancel (a := 1) (Rat.ne_of_gt hy)
  change 1/x ≤ 2*(1/(x+1))
  apply Rat.le_of_mul_le_mul_left (c := x*(x+1)) _ (Rat.mul_pos hx hy)
  have e1 : x*(x+1)*(1/x) = x+1 := by
    calc
      _ = (1/x*x)*(x+1) := by grind [Rat.mul_comm, Rat.mul_assoc]
      _ = _ := by rw [h1]; simp
  have e2 : x*(x+1)*(2*(1/(x+1))) = 2*x := by
    calc
      _ = (1/(x+1)*(x+1))*(2*x) := by grind [Rat.mul_comm, Rat.mul_assoc]
      _ = _ := by rw [h2]; simp
  rw [e1,e2]
  grind
def Original (xs : List Nat) : Rat := (xs.map fun (a : Nat) => 1/(a : Rat)).sum
def Shifted (xs : List Nat) : Rat := (xs.map fun (a : Nat) => 1/((a : Rat)+1)).sum

theorem sum_shift (xs : List Nat) (hp : ∀ a ∈ xs, 0 < a) :
    Original xs ≤ 2*Shifted xs := by
  induction xs with
  | nil => simp [Original,Shifted]
  | cons a xs ih =>
    have ha := reciprocal_shift a (hp a (by simp))
    have ht := ih (fun b hb => hp b (by simp [hb]))
    simp only [Original,Shifted,List.map_cons,List.sum_cons] at *
    grind [Rat.mul_add]
#print axioms sum_shift
#print axioms reciprocal_shift
end Erdos460Shift
