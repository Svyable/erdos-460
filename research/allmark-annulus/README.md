# Two-sided all-mark annulus: weaken the arithmetic gate

Partial reduction, not a solution. No divergence proof or bounded sequence.
Stacked on #120 at ea55ec3f6c248bf660b7f89e43fd8e699151e7c2, whose
underlying main is 70d833df35c76fa355398c5545412ef413c5ec8b.
Read-only analytic source: PR #95, current observed head
6d2092fe852ffd33aee3d72bb7a6f36e20c86c02, research/UpperBand.md,
equations (4)-(5), including the signed-weight error budget.
The analytic estimate remains written; not independently verified
by Lean. #114 discards selected points on the upper side of the
cutoff; the new annulus includes all points on BOTH sides, whether
selected or rejected. No status transfer from #95/#114.
Orientation and strict conventions as in #120. No external submission.

## Exact target and finite inequalities

For n>=2 and b in {false,true}, B_b(n) is the greedy positive
offset set: 0<a<n, accepted iff its mark n-a is coprime to all
earlier selected marks, and, for b=true, to n. The anchor is never
charged. Put X=log n, D=floor(sqrt(n-1)), and consider [L,D].
The unit has least factor infinity. For integers F,G>=1 write

    V = sum_{a selected in [L,D]} 1/a,
    R_G = sum_{L<=a<=D, P^-(n-a)>a/G} 1/a,
    U_F = sum_{L<=a<=D, P^-(n-a)>F*a} 1/a,
    N_{F,G} = sum_{L<=a<=D, a/G<P^-(n-a)<=F*a} 1/a.

All sums have the strict restriction 0<a<n. R_G and N contain
all qualifying marks, not just selected marks. In particular
R_G=U_F+N_{F,G}. Every U_F mark is forced in either convention:
a common prime with an earlier mark would be <=a.

A relaxed mark absent from the actual greedy set belongs to N.
Every selected mark absent from R_G has a genuine least prime
p with G*p<=a. These p are distinct, by pairwise coprimality of
selected marks, and are <n. Thus

    R_G <= V + N_{F,G},
    V <= R_G + (1/G)*sum_{p<n, p prime} 1/p
        <= R_G + (1+log n)/G.                         (A)

Neither inequality assumes a uniform lower bound on rough counts
or a small multiplicity of arbitrary blockers. The second bound
even uses only the elementary integer harmonic sum.

Annulus.lean proves the exact scaled finite form:
exact_annulus_sandwich uses a duplicate-free strict list xs,
arbitrary integer weights K/a, and produces an actual nodup prime
list paying the second bound. Take K a positive common multiple
of 1,...,n-1 (e.g. n!) for exact rational reciprocal scaling.
The first inequality charges all annulus marks, not only selected
ones. The code imports Transport and AcquisitionFixedPoint;
Prime is the already-existing core definition. Least is proved
to exist for every mark>1 and to be prime. The all-divisor rough
predicate is equivalent to the least-factor test: for nonunit
positive marks the least divisor is prime and divides the mark.
near_row proves the precise quotient reconstruction below,
including j<G and strict offset a<n. No analytic assumptions
appear in these declarations.

## WRITTEN CONDITIONAL THEOREM: a genuine all-mark bound

Assume the written PR95 two-coordinate sieve (4)-(5) and its
uniform error calculation. Let W satisfy the range in PR95,
(C X^2 log X)^(1/3)<=W<=X^0.9, take L=ceil(exp(2W)), and let
G>=1 satisfy log G<=c W^3/X^2 for sufficiently small c.
For all sufficiently large n, uniformly in 1<=F<=G,

    N_{F,G} << (1+log G) X^2/W^3.                    (B)

The assertion is for the strict middle D=floor(sqrt(n-1)).
It is not a result obtained by applying a pairwise-coprime bound
to a set of non-coprime marks. Proof uses the underlying arithmetic
row estimate, with selection dropped at the beginning.

First, G=n^o(1) in the specified range of W. Prime marks m=n-a
in this slice have p=m>=n-D>G*D>=F*a for sufficiently large n.
They do not belong to N; the unit cannot belong either.
For a remaining annulus mark, p=P^-(n-a) is prime and
p<=sqrt(n), with p>a/G>=exp(2W)/G>exp(W) for large n.
Write a=r+j*p, r=n mod p, j=floor(a/p)<G. Then

    n-a=p*(floor(n/p)-j),        a/p>=1/F>=1/G.

The cofactor is positive and all its prime divisors are >=p,
allowing equality. Conversely a qualifying (p,j) gives at most
one such a. There is no assumption that p is used only once:
every quotient index j is counted.

Consider a dyadic p block P<p<=2P, u=log P. All such blocks have
u>=W-log 2 and P<=sqrt(n). Put Z=exp(eta*u^3/X^2) as in PR95.
For fixed j and an interval I in [0,1) of length t>=1/(2G),
PR95's written equation (4) bounds

    #{p prime in (P,2P] : {n/p} in I,
              floor(n/p)-j has no prime divisor <=Z}
       << t P/(u log Z).                             (C)

Here and below the cofactor is restricted to positive integers
when interpreting roughness. The key extension is uniformity
for EVERY integer j>=0, not just j<=X^2. This is already supported
by the written derivation of (4), not an extrapolation of a
statement with a fixed j-range: the label congruence in (5) uses
only (j mod e). The interval shifted by j mod e is still an
interval of length t/e within [0,1). The exponential-sum,
discrepancy, lcm and signed weight error bounds are independent
of the location of that interval and of j. Positivity of the
squared Selberg weights allows dropping any nonpositive
cofactor cells in the majorized sum. No new prime distribution
or independence premise is asserted. If the analytic input in
#95 fails, (B) is not certified.

For j>=1 use I=[0,1) and 1/a<=1/(jP).
The harmonic contribution over all j=1,...,G-1 is therefore
O((1+log G)/(u log Z)). For j=0 partition [1/G,1)
into dyadic fractional intervals [2^(-s-1),2^(-s)), retaining
the complete final intersecting interval. Each has length
t>=1/(2G) and r>=t*p>t*P. By (C) each contributes
O(1/(u log Z)); there are O(1+log G) such intervals.
For G=1 the j=0 and positive-j ranges are empty.
(The N_{1,1} predicate is itself empty.)
Thus all cells in this prime block cost
O((1+log G)*X^2/u^4). Summing over dyadic P gives (B):
sum_{u>=W-log 2 on the log 2 grid} u^(-4)=O(W^(-3)).
The proof uses no coprimality between different marks, no
owner uniqueness, and no averaging over n.

## Consequence 1: super-polylogarithmic relaxation at the original L

Take W=X^(2/3)(log X)^(2/3), F=floor(X), and
G=floor(exp((log X)^(3/2))). For large n these are in the
permitted parameter range, F<=G and G/X->infinity.
The bounds give, pointwise in n,

    0 <= R_G - U_F = N_{F,G} << 1/sqrt(log X),
    -N_{F,G} <= V - R_G <= (1+X)/G.

So V=R_G+O(1/sqrt(log X)), uniformly in either convention.
In particular it is enough to analyze an ALL-MARK lower
threshold a/G, which is smaller than a/X^K for every fixed K
at large n. Neither relaxed roughness nor membership in N
implies individual greedy acceptance: only the total error
is controlled. This is stronger on the lower-cutoff side than
discarding only selected near-threshold marks.

With the written fixed-power tail bound from Escape.md,
W_b(n)=lower_b(n;L)+R_G(n;L,D)+O(1), with all quantities
evaluated at the SAME n. For exact primorials, the anchored
lower term equals 1+the selected weight Y<a<L for large Y.
No change of anchored/unanchored convention or transfer of
rough labels across the adjacent-endpoint shift.

## Consequence 2: bounded-error earlier transition

For fixed K>1, take W=(C X^2 log X)^(1/3) with C sufficiently
large depending on K and PR95's constants, G=floor(X^K),
F=floor(X). Then (B) is O(1), while (1+X)/G=o(1).
The same boundedness/divergence equivalence is valid at
L=ceil(exp(2(C X^2 log X)^(1/3))), with the weaker arithmetic
cutoff a/G. The vanishing-error statement from Consequence 1
does NOT apply to this smaller L.

## Direct lower-sieve wall (not a universal impossibility theorem)

One might try to reverse (C) to get a uniform lower bound for
deep marks. That reversal has incompatible parameters under
the same absolute discrepancy budget. For a first-hit cell
p~P, a~A with p>F*a, put u=log P and v=log A.
The fractional interval length is O(A/P), so to resolve its
main term using an absolute saving exp(-E) requires
u-v<=E+O(1), where E=kappa*u^3/X^2 with small kappa.
Even before paying for the extra F, sieving the cofactor at
the required deep cutoff needs log A<=E+O(1) within the same
level budget. Adding gives u<=2E+O(1).
But u<=X/2 gives E<=kappa*u/4; for sufficiently small kappa
and growing u these conditions are inconsistent. The integer
scalar incompatibility is certified by rectangle_budget_impossible.
It is not a lower-bound theorem and does not forbid a different
method, stronger discrepancy estimates, cancellation in weighted
cells or an argument that never pays the two budgets separately.
The relaxed threshold a/G still has log(a/G)=(1-o(1))*log a
uniformly above L; it has not reached the classical lower-sieve
range. Thus the all-mark relaxation alone does not close the
pointwise question.

## Certification and boundaries

Lean 4.36.0, core-only. Sixteen named audits in Annulus.lean,
standard axioms only; exact_annulus_sandwich is the final finite
claim. Initial strict runs caught a deprecated dite lemma name,
an invalid simp refolding attempt and a missing implicit
parameter; repaired. No committed sorry or custom axioms.
No full Lake build or analytic verification claimed.

check.py: independent actual gcd and prime-event scans,
literal reconstruction of every annulus row (including
rejected marks), exact Fraction sums. n=2..400, both
conventions, F=1,2,4, G=1,2,3,5,13, multiple slices.
798 scans, 1,197,000 all-mark predicate checks, 59,850
weighted slices, 155,301 actual least-factor rows,
102,606 relaxed rejected incidences, 102,966 far-charge
incidences. Sharp lower cutoff equality, upper cutoff
equality, unit, empty slice, repeated least factor (13^2),
nonpositive row exclusion. Falsifier to pointwise forcing:
anchored n=10,a=7,mark=3,G=3,F=1 is relaxed, anchor
coprime but rejected by the actual positive owner at a=1.
No finite sample is claimed to reach the asymptotic L scale.

Replay: bash research/allmark-annulus/replay.sh.
Workflow pins the exact head; keep draft until exact-head CI
and the written analytic dependencies are reviewed.

Residual (one clause): prove uniform divergence of the same-n
lower weight plus R_G, or exhibit an unbounded sequence on
which that sum stays bounded.
