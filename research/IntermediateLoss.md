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
