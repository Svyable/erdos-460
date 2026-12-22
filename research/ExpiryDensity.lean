import research.Distinct
import DensityOneUnconditional

open Filter
open scoped Topology

namespace Erdos460.Distinct

/-- The mass from distinct expiry times, with least prime exceeding
the fourth power of the offset, exceeds every fixed threshold on a
density-one set of endpoints, after any fixed lower offset cutoff. -/
theorem density (L : ℕ) (C : ℝ) :
    Tendsto (fun N : ℕ => (misses L C N : ℝ)/N) atTop (𝓝 0) :=
  density_of_mertens PeriodVariance.mertensLower_holds L C

end Erdos460.Distinct

#print axioms Erdos460.Distinct.density
