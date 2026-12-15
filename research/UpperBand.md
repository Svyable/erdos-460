# Removing the upper-range greedy decisions

Written analytic proof candidate. The new Lean file proves the finite
decomposition, factor identities and injective charging step. It does
not formalize the exponential sum, discrepancy or sieve estimates.

## Statement

Use natural logarithms. Let X = log n, take a sufficiently large absolute
C, and choose real W and integer F with

    (C X² log X)^(1/3) <= W <= X^0.9,       1 <= F <= exp(c W³/X²)

for a sufficiently small absolute c. Write L = ceil(exp(2W)).
For any pairwise coprime set A of marks m in [1,n), put a=n-m
and P⁻(1)=infinity. Uniformly for every D < n,

    sum_{m in A, L<=a<=D, P⁻(m)<=F a} 1/a
         << 1/X + (log X + log F) X²/W³.                       (1)

In particular, take W = X^(2/3) (log X)^(2/3) and F = floor(X).
The right hand side is O(1/log X). For either greedy convention
the selected sum on [L,D] therefore equals

    sum_{L<=a<=D, P⁻(n-a)>F a} 1/a + O(1/log X).               (2)

The sum displayed here has no greedy input. Every term is forced,
since a shared prime with an earlier mark would divide a positive
difference at most a. The estimate is pointwise, including n=P(Y).
It allows the stronger cutoff F a even on the rough component.

For F=1 and W at its stated lower limit, (1) gives O(1). Below L
each selected proper mark has a distinct least prime p<=a<L, so
its weight is at most 1/p. Mertens gives the pointwise corollary

    properWeight(n,A) <= (2/3) log log n
                         + (1/3) log log log n + O(1).          (3)

Here proper means P⁻(m)<=a. This is an upper bound only.

## Proof of (1)

If m=1 the test never passes. First dispose of prime marks: for those
in (1), n-a<=Fa, whence a>=n/(F+1). Each dyadic shell of offsets
of size H there contributes O(1/log H), by the uniform interval
upper sieve in [Escape.md](Escape.md). As log F=o(X), the cost is
O((1+log F)/X), absorbed in (1) since W<=X. This step is needed
even when D is close to n.

Now m is composite with p=P⁻(m)<=sqrt(n). Distinct selected marks have
distinct p. The terms p<=exp(W) cost at most exp(-W). Those with
a>=X²p cost at most X^(-2) sum_{p<=sqrt(n)} 1/p = O(1/X).
In the remaining range we have

    exp(W)<p<=sqrt(n),       1/F <= a/p < X²,
    j=floor(a/p),            k=m/p=floor(n/p)-j.

Both p and k have no prime factor strictly below p. Equality of
the least factors can occur, for instance n=210, a=41, m=13².
In the rest of the proof drop selection and count the possible pairs
(p,j). Each determines at most one a.

### Sifting two variables with different cutoffs

Fix P<p<=2P on a dyadic grid meeting the remaining range, u=log P.
Thus u>=W-log 2 and P<=sqrt(n). For any interval I in [0,1)
of length t>=1/(2F), and fixed j, we claim

    #{p prime in the block : {n/p} in I,
            floor(n/p)-j has no prime divisor <=Z}
      << t P /(u log Z),                                      (4)

where Z=exp(eta u³/X²) for a small absolute eta>0. We use half-open
intervals. Here {x} denotes fractional part. We can take Z<P and
need only 0<=j<=X². The proof sifts the integer variable running
over possible p as well as its cofactor. Sifting only the cofactor
without saving a factor 1/u on the first variable would not suffice.

For positive d<=P^(1/5), e<=Z² count integers b in (P,2P] with
d|b, e|floor(n/b)-j, and {n/b} in I. Substituting b=dv, the latter
two conditions become the single interval

    {n/(dev)} in ((j mod e) + I)/e.

No coprimality condition between d and e occurs. There is an
absolute beta>0, independent of eta for eta sufficiently small, such
that the count equals

    t P/(de) + O((P/d) exp(-beta u³/X²)).                       (5)

Indeed apply Erdős–Turán to v in (V,2V], V=P/d, at height
floor(exp(u³/X²)). By [Suzuki, arXiv:1811.02556v2, Lemma 3,
page 8](https://arxiv.org/pdf/1811.02556v2#page=8), the h-th sum,
with Q=hn/(de), is bounded by

    O(V exp(-gamma (log V)³/(log Q)²) + V²/Q).

We have log V>=4u/5, log Q comparable to X, and V/Q=Pe/(hn)
<= exp(-X/2+2 eta u³/X²). Since u<=X/2, both terms save
exp(-beta' u³/X²) relative to V with beta'>0. The harmonic
frequency factor O(1+u³/X²), endpoint rounding O(1), and the
discrepancy truncation error are absorbed by decreasing beta.
This uses the integer exponential sum, not a power-saving extension
of Suzuki's logarithmic estimate over primes.

Apply square Selberg majorants separately with cutoffs R=P^(1/10)
on b and Z on floor(n/b)-j. At cutoff B use squarefree weights

    G_B = sum_{r<=B, squarefree} 1/phi(r),
    lambda_s = mu(s) s/phi(s) / G_B
             * sum_{r<=B/s, squarefree, gcd(r,s)=1} 1/phi(r)

for squarefree s<=B and zero otherwise. As in Escape.md, lambda_1=1,
G_B >> log B and sum_{s,t} lambda_s lambda_t/[s,t]=1/G_B,
where [s,t] denotes lcm. Also |lambda_s|<=1 since the products of
each r in the inner sum with the divisors of s are distinct squarefree
integers <=B, contributing the inner sum times s/phi(s) to G_B.

The product of the two squared divisor sums majorizes the indicator
in (4). In (5) use d=[s1,s2] on the first variable and e=[r1,r2]
on the second. The main term factors exactly as t P/(G_R G_Z).
For the error use

    sum_{s1,s2<=R} 1/[s1,s2] << (1+log R)^3,

obtained by grouping by gcd and summing two harmonic sums. The
second pair has at most Z² choices. Thus the total error is

    << P exp(-beta u³/X²) (1+u)^3 Z².

Choose eta<beta/8, then c<beta/32, then C sufficiently large.
Since u>=W-log 2 and W³/X²>=C log X, this is O(t P/(u log Z))
even for the shortest interval. This proves (4).

### Returning to reciprocal weight

For 1<=j<=X², take I=[0,1) and use 1/a<=1/(jP). These terms
cost O(log X/(u log Z)) per block. For j=0, use dyadic intervals
[2^(-s-1),2^(-s)) meeting [1/F,1) in positive length, keeping
the entire last interval. Each has length t>=1/(2F) and a>=tP.
They cost O((1+log F)/(u log Z)) in total. In particular there is
no factor F lost to the singular reciprocal at the first hit.
The case F=1 has no j=0 terms.

Summing the resulting estimate costs at most a constant times

    (log X + log F) X² sum_{dyadic P, log P>=W-log 2} (log P)^(-4)
      << (log X + log F) X²/W³.

This completes (1).

## Exact remaining question

For the primorial strict middle let D=floor(sqrt(n-1)) and take
the parameters of (2). Up to a nonnegative error tending to zero,

    M(Y) = selected weight on Y<a<L
         + sum_{L<=a<=D, P⁻(n-a)>floor(log n) a} 1/a.

A bounded subsequence requires both nonnegative quantities bounded
on the same sequence. Divergence of either would rule that out.
The argument does not prove either outcome. In particular rough
terms with all factors above the enlarged threshold remain.
The proper upper bound (3) cannot decide full divergence.

## Replay

    python3 research/check_upper_band.py
    python3 -O research/check_upper_band.py

After building the two modules in DelayObstruction.md:

    lake env lean -DwarningAsError=true -o .lake/build/lib/lean/research/UpperBand.olean research/UpperBand.lean
    lake env leanchecker -v research.UpperBand

The Python controls include both conventions, arbitrary admissible
sets on small inputs, repeated prime factors, equality at the cutoff,
the unit, an empty slice, and exact rational interval tests for (5).
They test identities, not the asymptotic estimate. No novelty claim.

## Finite bound without a greedy input

[UpperBudget.lean](UpperBudget.lean) gives a second step. For any integers
L,J>=1 and B>=0, form rows indexed by primes B<p<n. At 0<=j<J set
m=p(floor(n/p)-j), ignoring nonpositive marks and m>=n. Retain the cell
exactly when

    1<m<n,    L<=n-m<=D,    P⁻(m)=p,    p<=F(n-m).

Let S be the sum of 1/(n-m) over those cells, written sieveBill in Lean.
Neither a greedy set nor a choice of blockers enters this definition.
The finite remainder for every admissible selection is at most

    B/L + (1/J) sum_{p<n} 1/p + S.                              (6)

Indeed, distinct selected fringe marks have distinct least prime factors.
For p<=B use 1/L. For p>B with a>=Jp use 1/(Jp). Otherwise
j=floor(a/p)<J reconstructs m exactly in the row for p. This also
explains the strict inequality at Jp and why truncating natural subtraction
cannot create a fictitious cell. Applying (6) in both scans at the same n
bounds the absolute difference of their slice weights by one copy of
(6), since they have the same lower endpoint, the weight of deepBand.

For (1) take B=floor(exp W) and J=ceil(X²). The sieve calculation applies
to S itself: no selection hypothesis was used in counting those rows.
Prime marks in S occur only at j=0, so the prime-mark estimate still
applies. The remaining rows have p<=sqrt(n). Thus (2) also gives a
same-endpoint difference O(1/log X) on the upper interval. This leaves
open both the behavior below L and the size of the common forced part.

With UpperBand.olean built as above, replay the additional file with

    lake env lean -DwarningAsError=true -o .lake/build/lib/lean/research/UpperBudget.olean research/UpperBudget.lean
    lake env leanchecker -v research.UpperBudget

The Python controls independently reconstruct the row set by direct
factorization and test each of the three contributions through n=150.

## Counting the rows at a fixed index

[UpperCells.lean](UpperCells.lean) connects (6) to the finite part of
(4). For b in a block X, a label (d,e) hits when d divides b and e
divides floor(n/b)-j. For j<=floor(n/b), 0<=l<=u<=b and b,e positive,
the second condition together with l<=n mod b<u is equivalent to

    b (j mod e) + l <= n mod (be) < b (j mod e) + u.

This identity even permits common factors of b and e. On an actual row
of (6), a hitting coordinate between 2 and b-1 would divide the mark
whose least prime factor is b. Consequently only the unit label hits if
both coordinates are positive and less than every b in X. This uses
strict cutoffs and allows b² to divide the mark.

For any real weights w on such a finite label set containing (1,1)
with w(1,1)=1, sum the square of the hitting weight over X. Each row
contributes one. All other contributions are nonnegative. Expanding
the square gives the upper bound in row_cell_bound, with coefficients
w(s)w(t) times the hit counts at the two coordinatewise lcms.
The signs matter when substituting estimates for the counts. The
analytic bound (5) is still needed to control the errors.

After UpperBudget.olean, run

    lake env lean -DwarningAsError=true -o .lake/build/lib/lean/research/UpperCells.olean research/UpperCells.lean
    lake env leanchecker -v research.UpperCells

## The original strict quantifiers

[StrictCore.lean](StrictCore.lean) uses D = Nat.sqrt (n-1), including
when n is a square. If Y<L, the exact lower quantity is

    middleCore = weight of selected Y<a<L with a²<n
               + weight of deepBand on L<=a<=D.

The finite strict_core_bounds sandwiches the original middle weight
between middleCore and middleCore plus (6). For n=P(Y), bounded_iff_core
takes an explicit eventual constant bound for (6) as input. It applies
the two inequalities on the very same cofinal set, using max(K,N)
to handle the finite initial segment. In the reverse direction the new
constant is C+E. Only the written argument supplies the analytic estimate
of (6). The question whether middleCore is bounded along a subsequence
is still open.

    lake env lean -DwarningAsError=true -o .lake/build/lib/lean/research/StrictCore.olean research/StrictCore.lean
    lake env leanchecker -v research.StrictCore
