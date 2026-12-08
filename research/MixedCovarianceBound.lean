module
public import Mathlib.Tactic

@[expose] public section
namespace Erdos460.MixedCovariance

theorem quadratic_block_bound {x u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : x ^ 2 ≤ u ^ 2 + v * x) : x ≤ u + v := by
  by_contra hn
  have hlt : u + v < x := lt_of_not_ge hn
  have hp : 0 < (x - u - v) * (x + u) :=
    mul_pos (by linarith) (by linarith)
  nlinarith

end Erdos460.MixedCovariance

#print axioms Erdos460.MixedCovariance.quadratic_block_bound
