import Init
namespace MiddleHeight
theorem product_lower (L : List Nat) (z : Nat)
    (h : ∀ p ∈ L, z ≤ p) : z ^ L.length ≤ L.prod := by
  induction L with
  | nil => simp
  | cons p t ih =>
    simp only [List.length_cons, List.prod_cons, Nat.pow_succ]
    rw [Nat.mul_comm (z ^ t.length) z]
    exact Nat.mul_le_mul (h p (by simp)) (ih (fun x hx => h x (by simp [hx])))
#print axioms product_lower
end MiddleHeight
namespace MiddleHeight
theorem count_height (L : List Nat) (z m : Nat)
    (h : ∀ p ∈ L, z ≤ p) (hd : L.prod ∣ m) (hm : 0 < m) :
    z ^ L.length ≤ m :=
  Nat.le_trans (product_lower L z h) (Nat.le_of_dvd hm hd)
#print axioms count_height
end MiddleHeight
