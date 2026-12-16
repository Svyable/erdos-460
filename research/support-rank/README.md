# Unbounded prime-support witness rank

Status: written finite theorem and explicit endpoint construction; Lean candidate
against the existing AcquisitionFixedPoint model; exact-head CI required.
No resolution of the anchored Erdős #460 apex or mathematical priority claim.

## Definition and exact obstruction

Use the anchored strict scan at n: a=0 is selected; scan 1,...,n-1.
Write the selected marks as n-a. For a proposed history S, a late support
cover at offset d<n, n-d>1, is a list L of selected offsets b>d such that
every prime dividing n-d divides some n-b for b in L. Its rank is the
number of blocks in L (duplicates cannot help).

Every true greedy history has no late support cover. Indeed all earlier
selected marks are coprime to every later mark in L. If an earlier mark
shared a prime with n-d, that prime would also occur in L, contradiction.
Thus d would be selected; it then shares a prime with a later selected
mark, again contradiction. Conversely, for a pairwise coprime history
covering all primes <=n, including anchor and unit, no late support cover
implies the greedy rule: a missed admissible nonunit d has every prime
assigned to a later owner, giving a cover. This is a geometric restatement
of the existing exact ledger (coverage and synchrony), not a replacement
for its certification.

The new result is that NO fixed rank suffices, even when all prime
ownership is complete and each block is individually maximal.

For any k>=1 choose D larger than at least k+1 distinct primes and set
n=P(D)+1, where P(D) is the product of primes <=D. Choose D>=4 with n>D.
Take the genuine descending scan except omit offset 1, even though it
would have been accepted. At all other offsets use the same greedy rule.
The resulting S includes the anchor and unit, is pairwise coprime, and
owns every prime <=n: the only skipped mark n-1 is composite, so no
prime's own occurrence is skipped. An unowned prime would be accepted
at its own occurrence.

For every prime p with p+1<=D, the mark n-(p+1) is divisible by p.
A collision with an earlier mark at b<p+1 would have a prime q dividing
the gap p+1-b, hence q<=D. All such q divide n-1, so q divides p and
must equal p. Since 1<=p+1-b<=p+1<2p, the only possible gap is p,
i.e. b=1, the skipped offset. Thus p+1 really is selected; the p-owners
are all distinct. Any late support cover of n-1 must contain each of
these slots. This is not a claim merely about feasible CRT residues:
it uses the complete actual one-skip scan through offset n-1.

At every other nonunit offset d the actual admission rule applies,
so there is no late cover there. At d=1 all prime factors of n-1 have
later owners, and every cover has rank >= # {p prime : p+1<=D} > k.
Hence S passes every rank-k test while not being a greedy history.
The least true greedy positive offset is always 1. Endpoint height is
exact: n=P(D)+1, not an unspecified CRT representative.

## Falsifier and controls

n=7: true marks [7,6,5,1], fake [7,5,4,3,1]. All rank-one tests pass,
but 6 uses two later owner blocks.
n=31: true marks [31,30,29,23,19,17,13,11,7,1];
fake [31,29,28,27,25,23,19,17,13,11,1]. Every rank-two test passes.
At d=1, 30 is supported by the marks 28,27,25 (offsets 3,4,6).
The rank-three test fails. The independent checker exhausts complete
pairwise partitions with one-/two-block support constraints for smaller
n, not merely the one-skip family. It finds the first failures at 7,31.

## Same-endpoint consequence and exact wall

The finite rank tests do not capture greedy history uniformly; in
particular a proof based on bounding owner-pair spacing or checking
only pair support unions must supply a genuine higher-rank argument.
This does NOT kill every lower bound using rank-k relaxations:
a relaxation might already imply divergence of cost without being exact.

The fake family is not a candidate counterexample to #460. It omits
offset 1 and takes many p+1 instead. In fact its prefix cost is at least
sum_{p<D} 1/(p+1), which diverges by the prime reciprocal theorem.
No bounded full greedy endpoint sequence has been constructed.

Exact remaining flip: show that for every fixed C and sufficiently
large n, every complete synchronized ledger of harmonic cost <=C has
an uncovered mark (a late support cover of unrestricted rank), or give
an explicit unbounded sequence of genuine greedy histories of bounded
full cost. For a proof via bounded rank relaxations, the needed stronger
statement is that low-cost complete ledgers always have a bounded-rank
violation with rank bound depending only on C. The construction above
does not decide that low-cost statement.

## Reproduction

Lean pin: leanprover/lean4:v4.36.0. Parent:
f1f50e81bb4cd59aa74103974ea60395b4770859.
Run bash research/support-rank/check.sh from repo root. The workflow
checks out the exact PR head, compiles the existing acquisition model,
checks the new Lean module with warningAsError, audits its 19 declaration
axiom reports, and independently replays the arithmetic falsifiers.
No merge, registry, upstream submission, or analytic proof certification.
