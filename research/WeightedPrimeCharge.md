# Weighted prime charges for the anchored greedy exchange

This extends the finite exchange construction in
[UnboundedCompatibleLoss.md](UnboundedCompatibleLoss.md). It does not
resolve Erdős #460.

## Lean statements

* `Batch.charge_witness`: every extra displaced offset can be charged to a
  prime from an actual inserted translate. That prime exceeds the cutoff
  and does not exceed the displaced offset.
* `Batch.weighted_removal_cost`: extra removals cost at most
  `∑ d ∈ F, ∑ q ∈ (n-d).primeFactors.filter (fun q => D < q), w q`.
  The proof injects displaced offsets into the target-prime incidences.
  There is no exponential-cutoff hypothesis.
* `mass_le_blocker_prime_budget` and `Swap.gain_le_blocker_prime_budget`:
  a compatible set of insertions that hit one blocker uses distinct
  prime factors of its translate. Their reciprocal contribution is at most
  the sum of `w (b+q)` over primes dividing `n-b`; the net gain also pays
  `w b`.

Run `lake env bash research/check-rejected-loss.sh` after preparing
the pinned Mathlib cache. This builds the finite proof and audits the
transitive axioms with warnings as errors.

## Analytic extension (written; not a Lean claim)

Let Γ₁(n) maximize the net gain from removing offset 1, inserting
compatible offsets uniquely rejected by 1, and removing any further
greedy offsets needed to keep compatibility. Then the predicted sharp
constant, by the argument below and Mertens' theorem for prime
reciprocals, is

    limsup (Γ₁(n) - log log log n) =
      B₁ - sum_{p prime} 1/(p(p+1)) - 1,

where B₁ is the prime Mertens constant. No priority claim is made.

For the upper bound, use the single-blocker prime budget and split the
prime divisors of n−1 at log(n−1). The larger primes contribute
O(1/log log n), since their product divides n−1. Mertens' theorem
evaluates the truncated sum of 1/(p+1).

For the lower bound, take D=P+1, M the product of primes through D,
and n=1+Mt with 1≤t≤D². Insert all d=1+p with p≤P prime. The
small-prime collision rules of the existing CRT construction still
apply: prime p is the only factor at most D of n−d. At such an endpoint,
averaging the finite incidence charge gives o(1) total loss from extra
removals. For D<q≤D², the divisibility condition q | (Mt−p) occupies one
residue class modulo q. The average charge per target in this range is
bounded by the sum of q⁻²+1/(D²q), which is O(1/D). For q>D², each
translate has O(D/log D) distinct prime factors in the range, since it
is at most MD² and M≤4^D. This adds O(1/(D log D)) per target.
The resulting total loss is O(π(P)/D)=o(1). The same endpoint enjoys
log log log n≤log log P+o(1), while the inserted mass is the sum of
1/(p+1) through P. This closes the opposite limsup inequality.

The exact finite average, analytic prime-counting estimates, and limsup
composition are not part of the Lean module.
