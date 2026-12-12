# Concentration on repeatedly reused prime labels

Parent: #187 at 1519e60791a747f89595b2ae55132aa4cf24e5dc. Pinned Lean 4.36.0.

## Finite statement

Write L(t)=floor(log base 2 of t). Fix one endpoint n, the original acquisition function tau and an original legal assignment sigma of rows (p,j) to prime labels q. The legal relation is imported unchanged from OwnerCuts. It requires q>Z>=R, Rq<p, q dividing the row cofactor, and 0<tau(q)<the actual row offset. Targets satisfy p<=n.

For common integer scale D and weights satisfying p*w(row)<=D*L(p), the new core first proves

    R sum_q w(chosen row at q) <= 8 D L(n)

for distinct PRIME LABELS q. Their actual owners need not be distinct. This strengthens the distinct-owner interface in #187 without changing the owner function or substituting labels for owners in the arithmetic.

Removing one row from each nonempty label fibre and inducting gives

    R * total mass assigned to labels used at most K times <= 8 D K L(n).

The exact same-endpoint consequence, for ANY original legal assignment, is

    R * full row mass <= 8 D K L(n) + R * mass on labels used more than K times.

The heavy mass is proved equal to a filter of the original row inventory. All row occurrences and full weights are retained. A complete nodup label inventory is explicit. No bounded selected cost, sieve estimate, candidate supply, graph injectivity, or replacement allocation is assumed.

If the original rows are distinct, each slot satisfies j<J and j<n/p, and J<=Z, then a given assigned q occurs at most once per target p. With the separate explicit hypothesis that every row target is prime, heavy_label_distinct_primes proves that each heavy q occurs at more than K DISTINCT target primes. This uses the parent's same_prime_two_slots_impossible lemma. The slot validity conditions are explicit because natural subtraction would otherwise allow zero cofactors.

## Written analytic consequence and remaining implication

For #170's normalized weights, X=log n, J=floor((log X)^2), R=floor(X^(1/4)), Z=X^A, the same logarithm conversion as #187 gives a pointwise O_A(K X^(3/4)/log X) bound for all rows carried by labels used at most K times, across all blocks. Hence K=o(X^(1/4) log X) retires o(X) mass. This conversion to real asymptotics remains written, not a Lean limit theorem.

Conditional on the parent's written Omega(X) candidate supply, almost all demand must use prime labels repeatedly across more than K distinct target primes. This is stronger than merely requiring many rows per owner, because one owner can possess many distinct labels.

The new finite theorem does not bound this remaining heavy SAME-label mass or the actual weighted Hall deficit. The missing arithmetic implication remains a uniform o(log n) estimate for the residual assignment excess or complete-neighborhood deficit on the same hypothetical endpoints with bounded FULL anchored cost. No divergence or bounded full-cost sequence is proved.

## Controls and verification

The independent checker compares gcd scans with prime-reservation scans for n=2..300 and tests original assignments, exact rational weights, all label fibres, low/heavy partitions and same-label target injectivity.

- n=61: actual owner 1 owns both labels 3 and 5; legal rows (19,0) and (11,0) show that distinct-label retirement allows shared owners.
- n=23: q=2 blocks slots 0 and 2 of target 5 when J=3. Dropping q>J destroys target injectivity.
- n=7: rows (7,1),(7,2) have truncated cofactor zero; dropping j<n/p also destroys the conclusion.
- A kernel control checks a nontrivial heavy partition.

Run bash research/check-label-multiplicity.sh. The script rebuilds the exact five-module closure, treats warnings as errors, requires thirteen named standard-only axiom reports, and runs the independent checker normally and with Python optimization. Verification status must be read at the exact commit; creating this source is not itself a successful build.

## Local checked source

The final source blob 122daa397e1645edaa0f854f0093324e697e776e compiled on Lean 4.36.0 with warnings fatal, exit 0, after a fresh four-module parent build. All thirteen named transitive axiom reports are standard-only. The independent checker passed normally and under optimization with 299 endpoints, 8,812 legal rows, 17,940 weighted partitions, 4,889 label fibres, 621 shared-owner cases and 6,195 nonzero-heavy controls. See label-multiplicity-evidence/local.log. Remote CI remains a separate exact-head gate.
