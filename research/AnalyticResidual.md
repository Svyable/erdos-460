# Analytic residual — separate from the finite Lean certificate

Status: written argument, no proof of pointwise divergence or bounded
full-weight subsequence. No analytic result is declared as an axiom.

## A concrete obstruction to a local-prefix compactness proof

The explicit sequence n_j=P(j)*(j+1) has growing initial prefix weight
1, but that observation cannot give full boundedness. In fact one can
force exactly the same growing initial pattern while making the full
weight arbitrarily large. The following elementary construction is
included as a logical falsifier, not as a novelty claim; compare the
more quantitative growing-wheel lift result in #133.

Fix j>=2. For D>=j choose n uniformly modulo P(D) subject to
n=0 modulo P(j). For every positive d<=D coprime to P(j), the
probability that all prime factors of n-d exceed d equals
    product_{j<p<=d}(1-1/p).
If d is not coprime to P(j), the probability is zero. This is exact
finite CRT: each additional prime p<=d forbids one residue. There
are no divisibility decisions by primes >d. After choosing the
residue, lift n to n>D^2, so every counted offset lies in the actual
strict forced middle.

The expected forced prefix weight is the rational number
    A_j(D)=sum_{1<=d<=D, gcd(d,P(j))=1}
           (1/d)*product_{j<p<=d}(1-1/p).
For each FIXED j, Mertens' product estimate bounds the product below
by a positive j-dependent constant divided by log d for d>=3.
The progression d=1 mod P(j) alone has divergent sum of 1/(d log d),
by the integral test. Thus A_j(D) is unbounded as D increases.

For each j choose the least D>=j with A_j(D)>j (a terminating exact
rational search by the preceding written argument). Enumerate the
finite allowed residues modulo P(D); choose the least residue
whose forced-prefix cost is >j. Such a residue exists by the
exact finite expectation. Lift it by P(D) to the least positive
integer n_j>D^2 and n_j>n_{j-1}. This specifies actual endpoints,
with the same initial positive selection {1} through j, yet
S(n_j)>=T(n_j)>j. The terminating search argument uses Mertens
and is not Lean-certified here. The construction is not the
negative sequence requested; it falsifies the inference from
bounded growing prefixes or a bounded profinite limit to bounded
full weights.

## The remaining joint pointwise implication

The exact same-endpoint identity in ExactQuestions.lean does not
need any analytic hypothesis. To choose an analytically useful
cutoff, use the written upper-band estimate in draft #95
96c08d858780536cbed3acaf4bee17544bc1ea99 (read-only pin), together
with the written uniform dyadic tail bound in Escape.md. Let
    X=log n,
    W=X^(2/3)*(log X)^(2/3),
    L(n)=ceil(exp(2W)),
    F(n)=max(1,floor(X)).
For large n these are the cutoffs of #95; define them arbitrarily
with F>=1 at small n. The claimed #95 estimate bounds the selected
fringe inside d*d<n by O(1/log X); the remaining selected tail
d*d>=n is O(1) by the dyadic bound. These analytic estimates are
written inputs, not imported kernel certificates. If validated,
there is an absolute uniform upper bound for the fringe.

The exact unresolved implication is then
    for every natural C there exists N such that for every n>=N,
    lowerWeight(n,L(n)) + deepWeight(n,L(n),F(n)) >= C.
Its negation supplies arbitrarily large actual endpoints with BOTH
components bounded by a common constant; the uniform fringe
bound then transfers to the full S. Equivalently one can prove
uniform divergence of the strict forced T, without relying on
the fringe estimate, or of the first-hit minorant in #119.
No estimate established here gives any of these uniformly.

For a negative primorial lane one may use the selected middle
Y<d, d*d<P(Y); the first prefix is 1 for large Y and the written
dyadic tail is uniformly bounded. A bounded middle sequence would
give a bounded full sequence, but primorial divergence alone
does not settle all n. No explicit bounded middle sequence has
been found.

The new triangular history constraint controls a *single*
chronological chain, including exact label sums and non-incidence
with earlier owners. To leverage it analytically requires a
same-endpoint weighted lower bound on distinct certified owner
events, or a bound on the extent to which many rejection chains
can reuse owners across scales. Nothing here asserts that
different paths are disjoint or that their costs add. This is
the missing implication beyond local spacing/product bounds.
