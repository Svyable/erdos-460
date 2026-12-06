module
public import ErdosAverageCertificates.Analytic.AggregateRoughSieveCompletion
public import ErdosAverageCertificates.Analytic.UpperDensityModel

@[expose] public section


/-!
# Unconditional average order and average saving

This module closes the paper's `thm:main` and `cor:average-saving` by feeding
the unconditional lower and upper mean estimates into the already verified
finite sandwich.  The convention at the paper's undefined values `n = 0, 1`
is explicit in `extremalPartialSum`, whose sum is over `Finset.Icc 1 N` and
whose total discrepancy from any alternative fixed convention is absorbed by
the displayed linear error.
-/

namespace ErdosAverageCertificates

noncomputable section

/-- Unconditional paper theorem `thm:main`: the exact extremal partial sum is
`e^{-γ} N log log N` with a uniform `O(N)` error. -/
theorem averageOrder_unconditional :
    HasLinearError extremalPartialSum erdosAverageMainTerm :=
  erdos_averageOrder_of_model_linearErrors
    lowerMean_unconditional upperMean_unconditional

/-- Unconditional first assertion of `cor:average-saving`: the extremal
partial sum is `e^{-γ}` times the averaged prime benchmark up to `O(N)`. -/
theorem averageSaving_unconditional :
    HasLinearError extremalPartialSum
      (fun N ↦ Real.exp (-Real.eulerMascheroniConstant) *
        primeBenchmarkPartialSum N) :=
  erdos_averageSaving_of_averageOrder averageOrder_unconditional

/-- Unconditional second assertion of `cor:average-saving`, with the positive
leading saving `1 - e^{-γ}` and an explicit finite `O(N)` witness. -/
theorem averageSaving_inequality_unconditional :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      extremalPartialSum N ≤ primeBenchmarkPartialSum N -
        (1 - Real.exp (-Real.eulerMascheroniConstant)) *
          primeBenchmarkMainTerm N + C * N :=
  erdos_averageSaving_inequality_of_averageOrder averageOrder_unconditional

end

end ErdosAverageCertificates
