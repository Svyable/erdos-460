# Relaxed rough-band bridge

Parent: PR #95 at 6d2092fe852ffd33aee3d72bb7a6f36e20c86c02.
The parent analytic estimate is written, not kernel-verified. This is a
new finite consequence of its arithmetic cell bill, not an independent
new sieve theorem and not a resolution of Erdős 460.

On L <= a=n-m <= D, let D_F be marks with m=1 or P^-(m)>F*a, and R_J
those with m=1 or P^-(m)>a/J. For F,J>=1 and J*B<=L, the difference
R_J minus D_F is exactly the arithmetic window fringe, with p=P^-(m)>B,
j=floor(a/p)<J. Its cells are bijective to the marks via
m=p*(floor(n/p)-j). Hence
  weight(R_J) = weight(D_F) + sieveBill(n,L,D,F,B,J).
No selection or pairwise-coprimality of R_J is needed. A selected
upper slice lies between weight(D_F) and weight(D_F)+E, where
E=B/L+charge(primesBelow n)/J+sieveBill. Thus its absolute difference
from weight(R_J) is at most E, not 2E, for either convention at the
same endpoint. The strict-middle bounded-subsequence equivalence now
holds for the low selected prefix plus R_J under the same eventual
bounded-error hypothesis as StrictCore, with the additional J*B<=L.

At X=log n, W=X^(2/3)(log X)^(2/3), B=floor(exp W),
L=ceil(exp(2W)), J=ceil(X^2), F=floor X, the new condition holds
eventually. If the parent's written uniform sieve estimate is valid,
E=O(1/log X). This weakens the required roughness threshold by roughly
X^3 relative to the deep version; no new asymptotic input is claimed.
The original #95 analytic estimate still needs formalization.

Controls: n=5, a=3, m=2 is a relaxed candidate with J=3 but is
rejected by the anchored scan. n=9, a=6, m=3 fails at J=2 exactly
and passes at J=3. Unit and empty slices are retained. Independent
exact-rational replay normal and -O: 19,008 configurations, 13,286
nonempty fringes, 19,848 convention-cases with rejected relaxed
candidates, all identities and inequalities passed. The test is
finite, not asymptotic evidence.

Replay: python3 research/check_relaxed_band.py; python3 -O
research/check_relaxed_band.py; parent middle workflow builds
dependencies then RelaxedBand.lean, checks warnings as errors,
leanchecker, and named standard-axiom reports. Exact-head CI is
required; local Lean unavailable. No admissions, novelty or registry
claim. Next flip: prove uniform supply of the relaxed upper band or a
bounded same-endpoint sequence for relaxedMiddleCore.
