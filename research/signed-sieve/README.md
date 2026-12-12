# Signed finite sieve certificates

Status: proof candidates pending exact-head Lean 4.36.0 CI. No pointwise resolution or mathematical priority claim.

## Exact formal target

For a finite list of positive moduli q and nonnegative rational coefficients c, define
K(h)=sum c*1_(q divides h). Assume the exact normalization sum c/q=1.
Then for every H:
sum_(h=1..H)(K(h)-1) = -sum c*(H mod q)/q <= 0.
Summation by parts gives the same nonpositive sign after weighting by a nonnegative nonincreasing sequence.

Prefix.lean derives the exact count, remainder identity and weighted-row result with core Lean only.
The normalization assumption is explicit: no arbitrary collection of overlapping moduli is asserted to satisfy it.

## Connection to the actual sieve

For distinct primes, local covariance factors are p(p-2)/(p-1)^2 + p/(p-1)^2*1_(p divides h).
Their nonnegative divisor expansion is normalized. The signed-prefix argument was already written in research/FullVarianceLogShells.md and research/ShortIntervalsAndProperTail.md. This contribution certifies finite proof obligations from that argument; it does not claim discovery of the prior written result.

The full sharp variance theorem needs the canonical coefficient construction, exact CRT moment transport, nested cutoffs, consecutive offsets and monotonic effective weights w_a*V_a. These bridges remain explicit obligations until certified. Individual covariances may be positive.

## Verification

The dedicated workflow compiles the exact source, audits every named target's transitive axioms against propext/Classical.choice/Quot.sound, then runs an independent original-gcd oracle under Python and Python -O. Falsifiers remove monotonicity, nested cutoffs, consecutive offsets, invertible progression steps and coprime moduli.

No unsafe proof escape, assumed custom axiom, or native_decide is used.
