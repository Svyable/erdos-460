# Intermediate-prime rejection at a fixed endpoint

The targets are ProblemSpec.RoughDiverges b and ProblemSpec.FullDiverges b
for each b. Both remain open. See research/IntermediateLoss.lean for
the finite loss identity, conditional implication, and unconditional obstruction.

## Uniformity in the randomized sieve (written)

Fix k ≥ 2, a,b > 0, 0 < λ < 1 and 0 < δ < 1. Use offsets X ≤ d < 2X,
d < n, passing the preliminary test P⁻(n−d) > X^δ. Use ∞ for the unit.
Write T = log log X and S = floor((log X)^b). Call s in [0,S] shallow
if ω(d−s) ≤ aT, counting distinct prime factors.

For a fixed tuple of k distinct shifts, take z = X^c with c positive,
smaller than δ and sufficiently small depending only on k. For every prime
q ≤ z forbid n mod q. For q > max(S,2k), select k−1 distinct shift
residues different from n mod q. Activate each selected residue independently
with probability λ. For *every* activation pattern let ν(q) count forbidden
residues. Thus 1 ≤ ν(q) ≤ k and ν(q)=1 for q ≤ 2k.

The dimension bound is uniform. For 2 ≤ w ≤ v ≤ z,

    ∏_{w≤q≤v} (1−ν(q)/q)⁻¹ ≤ C_k (log v/log w)^k.

Indeed for q>2k compare each factor with (1−1/q)^(−k), losing at most
exp(O_k(1/q²)), and use Mertens. All products here are over primes.
For squarefree r the interval discrepancy is at most k^ω(r) by CRT.
Take level D = X^(1/2). The upper fundamental lemma gives at most
O_k(X ∏_{q≤z}(1−ν(q)/q) + X^(1/2+o(1))) survivors, uniformly in n
and in the pattern. One may enlarge to the full shell for this upper bound.
The summed error follows from the divisor bound. See
[Tao, Notes 4, Corollary 19](https://terrytao.wordpress.com/2015/01/21/254a-notes-4-some-sieve-theory/).
Choose c small enough that log D/log z exceeds the dimension-k threshold.

Independence across primes makes the expected product at most

    O_k( (log X)⁻¹ (log S/log X)^((k−1)λ) )

for sufficiently large X, allowing constants depending on c. This follows
by factoring out the baseline product, leaving factors
1−(k−1)λ/(q−1) above max(S,2k). Each preliminary survivor with all k
shifts shallow survives activation with probability at least (1−λ)^(kaT).
Sum over O_k(S^k) tuples and divide by X. The bad reciprocal mass per shell is

    O( (log log X)^((k−1)λ) / (log X)^(1+η) ),
    η = (k−1)λ − kb − ka log(1/(1−λ)).

The error is absorbed for fixed parameters. If ka < k−1 the maximizer is
λ = 1−ka/(k−1). Otherwise the supremum is at zero. For k=2 and a=b=1/8
this gives λ=3/4 and η=1/2−log(4)/4 > 0. Thus all dyadic shells together
cost O(1), uniformly in n. The argument applies before final rejection.
This analytic estimate is not formalized here.

## Exact loss and obstruction

Let U be the distinct marks m=n−d left after preliminary sifting and
deletion. For m outside the rough set, the only charge is to p=P⁻(m)
in (X^δ,d]. Sum 1/d over each such fiber exactly once. The resulting L
satisfies W(U)−L = W(U ∩ roughSet n). The conditional theorem requires
arbitrarily large surplus at every sufficiently large n.

Take Q a positive multiple of (y+3)! and n=Q+1. All offsets 3 through
y+1 are rejected even in the full scan. Offset one owns Q and d−1
divides both Q and Q+1−d. In particular, for each odd prime p ≤ y
the mark Q−p has least factor p, is forced at Q−1, and loses at age
p+1. For all sufficiently large p it passes the preliminary test since
X^δ ≤ (p+1)^δ < p. Its weight is 1/(p+1). Prime reciprocal divergence
gives arbitrarily large loss beyond every fixed lower cutoff, even after
any bounded deletion. The quantified mask theorem permits the deletion
set to depend on Q and on the marks.

Consequently the growing-depth restriction alone cannot force any
surplus on these prefixes, even with arbitrarily large filtered supply.
The prefix can be short relative to log n. Neither the construction nor
the finite identity bounds the remaining tail. No counterexample to
pointwise divergence follows.

## Height-sensitive part of the loss

For n ≤ 2^H, H positive, discard every rejected mark with d ≥ H²(r+1),
where r=d−p. This costs at most 2 over *all* scales together. Indeed
p divides n−r, and at fixed r each label determines m=n−r−p. At most
H primes divide a positive integer ≤2^H. Sum H/(H²(r+1)) and use the
dyadic harmonic bound H+1. The same estimate works for any choice of
one blocking prime per discarded mark. The remaining least-factor
charges have d < H²(d−p+1). A lower bound for the surplus after those
charges is still required.

## Higher multiples and rational approximations (written only)

Put L = 2+log n for n≥2. Even allowing every possible blocking prime
p | n−d with p≤d<n, the sum of 1/d over incidences with p≥L³ and

    q |qd−kp| ≤ p/L³ for some 1 ≤ q < p and integer k

is O(1) uniformly in n. Here the bars denote absolute value. This
includes all multipliers k at q=1. Count each (d,p) once.

For a fixed p, d lies in one progression modulo p and starts at or
above p, so the entire incidence weight is ≤ L/p. In the zero-error
case p divides d and hence n. There are O(L) such primes, costing O(1/L).
For nonzero signed error r=qd−kp, work in dyadic bands P≤p<2P.
Then q |r| ≤ 2P/L³. There are O(P log(2P)/L³) possible pairs (q,r)
by harmonic summation. Each p divides qn−r, which is positive because
|r|≤p/L³<n and is at most 2n². Hence there are at most O(L/log P)
possible primes per pair. Multiplying by L/P costs O(1/L) per band.
There are O(L) bands. The argument is unconditional and uses no
hypothesis on the shifts. It leaves the nonresonant blockers untreated.

## All positive multiples at once

For 0 < H and n ≤ 2^H, put D = H(H+1)². Among all offsets
1 ≤ d < n discard a mark if **any** prime p dividing n−d satisfies

    p ≤ d  and  D(1 + d mod p) ≤ p.

Their total reciprocal weight is at most 1, without a preliminary sieve.
Here d mod p means the least nonnegative residue. The preceding rational
approximation argument for general q remains written only.

The Lean argument uses three counts at the same n.

1. On any one prime p, the quotient floor(d/p) is positive and injective
   on these offsets. The entire progression therefore costs ≤ (H+1)/p.
2. For r=d mod p every such prime divides n−r. At most H distinct labels
   occur at row r. It is enough to assign one eligible label to each mark.
3. The row costs at most H(H+1)/(D(r+1)). Dyadic summation gives at most
   1 in total. The general witness_cost permits arbitrary witness integers
   up to 2^H, row thresholds and a separate multiplier height J.

In particular, an actual earlier owner at offset b, including the anchor
b=0 when present, can block via p only at d≥p, with p dividing both n−b
and n−d. The total mass blocked by labels with p≥D(b+1) is at most 1.
This includes all repeats. The remaining labels may have much larger
owners or small primes relative to the endpoint height.

The theorem close_of_early is conditional. It still requires unbounded
pointwise supply after the other losses. Neither density-one results nor
the height estimate establishes this premise.

## Charging directly to the desired set

Let A be *any* collection of positive marks below n. A positive mark m
may enter the test set U if it belongs to A, or if some earlier t in A
(or t=n) shares a prime p with m such that

    p ≥ H(H+1) max(1,n−t).

Then W(U) ≤ 2 W(A) + 1. Use the actual marks t as rows with V(t)=t.
Their total cost is at most W(A) plus 1 for the endpoint. The marks in
A themselves cost at most W(A). The threshold saves a factor H+1 on
positive offsets compared with summing over all rows. The endpoint row
is allowed in the upper bound even when the scan omits the initial zero.

Taking A to be the rough marks or the actual greedy set gives an exact
divergence criterion in either case (paid_iff). The forward direction
takes U=A. For the converse one may count rejected marks satisfying this
test too. The remaining problem is to construct such sets U of arbitrarily
large weight at every sufficiently large endpoint.

## Arbitrary depth with no iteration loss

Let U consist of distinct positive marks strictly below n. Every mark
outside a designated root set R has an earlier parent t in U or the
endpoint n, sharing a prime

    p ≥ 2 H(H+1) max(1,n−t).

The parent can itself be a nonroot. Give each nonroot one such parent.
Apply shared_cost once, using the whole U as the parent set. This gives

    2 W(U − R) ≤ 1 + W(U),   hence   W(U) ≤ 1 + 2 W(R).

There is no depth factor. In particular the desired conclusion follows
if every sufficiently large endpoint has arbitrarily heavy such families
with only rough roots (in the quantifier order of close_of_forest).
This existence statement is still open. The test at n=68,769,988,741
has two links and the final mark is coprime to the first one.

## Pooling across parents and across rejected marks

In PooledLoss.lean a parent t in U or t=n may choose any finite list
of distinct pairs (p,J) with positive p dividing t. Each pair gives
credit c ≥ 0 to every m < t divisible by p with floor((n-m)/p) ≤ J.
The sum of c H_J/p (H_J is the Jth harmonic number) at t must be at most 1/max(1,n-t).
In particular composite divisors are allowed.

Since p divides t-m, every such m has offset at least p. The progression
estimate bounds the weighted credit from each pair by its cost. Sum in
the opposite order to get pooled_cost. Subtract the nonroot weight once
to obtain net_credit, with s(m) the sum of all credits received by m.

    ∑_{m in U minus R} (s(m)-1)/(n-m) ≤ 1 + W(U intersect R).

With rough roots, the left side counts only nonrough marks. Unbounded
net credit at every sufficiently large endpoint would imply both targets
for both conventions. No uniform construction is proved. Zero-credit
marks cost their full weight. Removing a mark from U also removes all
its outgoing credits.

At n=11 the rough parents 10 and 9 spend their full budgets on (2,2)
and (3,1) respectively. The nonrough child 6 gets 4/3+3/2 = 17/6. Deleting either
parent breaks the threshold 2. This illustrates pooling at fixed U,
without implying that either divergence problem is decided.

The example persists at every n=6k+5 for k≥1. The parents 6k+4 and
6k+3 are rough at offsets 1 and 2, since the second is odd. Their
common child 6k is nonrough and contributes weight 1/5 and net credit
11/30. Thus the uniform vanishing conclusion for large single links
in VanishingForest.md would be false for these pooled certificates.
The gain stays bounded in this family.
