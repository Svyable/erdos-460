# Full-neighborhood dyadic core

Bridge from PR #206 (91844bf6d80ede4f53c3062cd3201731fb401512) to the
complete-neighborhood core plan in PR #208 (1a784e536698a8bd9f4fef9a63b1a48abc32d5a5).
The latter peels a whole prime; this formulation peels a **pair** (q,m),
where m=floor(log2 p). It adapts the same-repository #208 recursive
certificate idea, not its proof status. No historical priority claim.

At each step choose a key with at most K remaining neighbors and delete
all those rows. Remove the key from the inventory. Every later row has
the original edge relation and can never be incident to that key again.
The finite recursion therefore terminates; each removed row is assigned
its actual deletion key, each key receives at most K rows, and the
weighted partition holds for every Boolean selector. Apply the #206
bound to the deleted rows with masked weights. The same residual works
for every cut; all surviving legal labels have >K neighbors IN THE
SAME dyadic target bucket, not merely total degree >K.

The certificate is not a matching and does not change owner capacity.
The original list may contain duplicate rows; the weight identity counts
multiplicities. To count distinct target primes, additionally use original
row Nodup, target primality and the J<=Z slot condition of #206.

The complete key inventory is an explicit hypothesis: include every
(q,log2 p) for each original Legal edge. One concrete sufficient inventory
is all primes <= n paired with every bit bucket <= log2 n. The theorem
constructs its own used-prime list for the deleted tickets.

Exact wall: the heavy-core mass on the SAME bounded-full-W endpoints,
and the written analytic supply. No divergence, solved status, novelty
priority, registry submission, or transfer of prior kernel status.

Validation: dedicated exact-head CI, Lean 4.36.0, twice compiled dependency
closure, two named standard-only audits, independent gcd replay normally
and optimized. Candidate until actual compiler success.

Independent V8 replay (integer gcd histories, BigInt rational weight comparison):
5,388 endpoint/parameter/cap cases, 36,999 row occurrences, 14,921 deleted rows,
2,805 nonempty residuals, 2,800 multi-round deletions. At n=46,R=1,J=2,Z=2,K=2,
the dyadic assignment uses a prime more than K times across buckets. This
is a strict allowance control, not a claim that the global core differs for
all deletion orders. Python checker and Lean gates remain pending.
