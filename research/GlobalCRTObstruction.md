# Local-height relaxation barrier and the global CRT obstruction

2026-12-07. Written mathematical reduction for full pointwise Erdős #460,
following merged #22/#25 and the activation-sensitive slab criterion in
PR #30. The result below is a barrier for a RELAXED proof strategy,
not a counterexample to the Erdős conjecture. The actual common-integer
divisibilities and greedy rejection constraints are deliberately not
assumed in the relaxation. No novelty or asymptotic Lean claim.

## 1. The relaxed model

Fix 1/3<theta<kappa<1/2, A sufficiently large that A*kappa>4,
and 0<epsilon<1. Let N tend to infinity through integers, T=log log N,
L=ceil((log N)^A), and M=N^epsilon. The target blocks are the complete
dyadic intervals [X,2X) with L<=X<=M.

The local owner-budget relaxation consists of distinct positive integer
owner offsets a<N, disjoint finite sets of distinct prime labels F_a
and the following necessary conditions inherited from actual arithmetic:

* every p in F_a is assigned once;
* product_{p in F_a} p <= N-a (individual arithmetic height);
* p<=a Q, Q=ceil((log N)^2);
* every assigned p has at least one activation block X in the
  target range with X^kappa<p and a+p<2X.

Use the same attenuated complexity B_N(a) from PR #30, treating these
assigned labels as the eligible primes, and the same local exceptional
threshold B_N(a)>log log log a. The relaxed owner cost is sum_a 1/a.
For each integer k define the exact upper-envelope capacity of the
exceptional assigned labels in its slab:

    E_k = sum_{a exceptional} sum_{p in F_a}
          sum_{L<=X<=M dyadic, k<=log log X<k+1,
               X^kappa<p, a+p<2X}
          1/[p log log X log(2+X/p)].

This is the capacity expression used in PR #30, not an actual count
of targets covered. In particular the local model does NOT require
p | N-a, least prime factor constraints on the actual N-a, or that
all rejected candidates are covered. It asks whether uniqueness,
individual height, allowed activation, and the reciprocal owner
budget alone force deficient slabs. The answer is no.

## 2. Construction saturating essentially all the required scales

Put Y=N^(1/(log T)^2). For large N we have Y<M. For each dyadic
prime bin [P,2P) fully contained in [2L,Y], define

    J_P = floor(log N / (2 log(2P))).

Partition the primes in the bin into full groups of J_P labels
(discard the final incomplete group). If G_P is the number of
full groups, assign the i-th group to a=P+i for 0<=i<G_P.

All offsets are distinct, since G_P<=P and the bins are disjoint.
Every p has a/p between 1/2 and 2. The product in each full group
is <=(2P)^J_P<=sqrt(N)<N-a for sufficiently large N.
The high-ratio condition p<=a Q holds trivially. A block with
X between 4p and 8p has a+p<2X and X^kappa<p for large p;
it also belongs to [L,M], because p<=Y and 8Y<M eventually.
So every assigned prime has genuine activation SUPPORT in the
sense of the relaxation.

The prime number upper bound gives G_P<=C P/[J_P log P].
Uniformly over the bins J_P>=c log N/log P, since
log(2P)<=log Y=log N/(log T)^2, tending to a small fraction of log N.
Consequently

    sum_a 1/a <= sum_P G_P/P
              <= C (# bins)/log N
              <= C log Y/log N
              = O(1/(log T)^2).

One may add an unlabelled owner at a=1 if a cost at least one
is desired; it does not affect any capacity. This model even
has vanishing cost before that addition. It is not the actual
greedy process, which selects offset one and has further obligations.

With a/p comparable to one, the attenuation factor rho(a,p) of
PR #30 is bounded below by an absolute positive constant for
large p. Thus B_N(a)>=c J_P>=c' (log T)^2. Meanwhile
log log log a<=log T, so EVERY labelled owner is exceptional
for sufficiently large N. This also satisfies the ordinary
growing comparable-prime multiplicity condition in PR #25 for
the local logarithmic threshold in PR #30, not necessarily the
different threshold used in the unweighted three-class reduction.

## 3. Uniform saturation of complete slabs

Consider all integer k with

    k >= log log(4L)+1,     k+1 <= log log(Y/4).

For the primes with k+1/4<=log log p<=k+1/2, consider dyadic X in

    4p <= X <= p^lambda,     lambda=exp(1/4).

They lie inside slab k, because log log X is between
log log p and log log p+1/4. They are in [L,M], have a+p<2X,
and X^kappa<p since kappa*lambda<1. Also
log(2+X/p) is comparable to 1+log(X/p).
The dyadic sum of its inverse over this range is at least
c log log p: writing j for successive doublings, the sum
dominates a constant multiple of the harmonic sum up to
c log p terms. Since log log X is comparable to log log p,
each retained prime contributes at least c/p to E_k.

Mertens' prime harmonic asymptotic, uniformly as the lower
endpoint tends to infinity, gives reciprocal mass 1/4+o(1)
for all primes in the specified log-log subinterval.
The loss from incomplete prime groups is at most
sum_{P>=2L} J_P/P <= C log N/(L log L)=o(1),
even over the entire collection of bins. Each prime in the
subinterval lies in a bin fully contained in [2L,Y] by
the margins in the definition of k. Hence there is an absolute
positive constant c_* (depending on fixed parameters at most)
such that for every such k,

    E_k >= c_*.

In particular the PR #30 threshold c0/(2 C1 k) is exceeded
for all these k, eventually. The weight of these complete slabs is

    sum 1/[k log(k+1)]
      = log log T - log log log T + O_A(1) -> infinity.

Indeed the lower endpoint of k is log T+O_A(1) and the upper
endpoint is T-2 log log T+O(1); compare the sum with the integral.
The omitted complete slabs carry bounded weight (in fact o(1)
at the upper end and O(1) suffices at the lower end).
Therefore local height, unique labels, activation support and
bounded owner cost are jointly compatible with saturation on
essentially all the required weighted slab measure.

**Barrier theorem:** an argument whose only hypotheses on the
exceptional owner schedule are precisely the relaxed conditions
of section 1 cannot establish that deficient slabs have divergent
weighted measure. The theorem does not refute any inequality
that also uses actual congruences or the greedy causal covering.
It does not prove that the assigned primes can be realized by
one integer N; this missing constraint is the point of the example.

## 4. Actual saturated slabs imply global CRT compression

Now return to the actual greedy process at integer n and the
eligible exceptional primes of PR #30. For a saturated complete
slab k let F_k be the distinct exceptional primes with at least
one activation block in that slab. Let

    Q_k = product_{p in F_k} p.

The normalized full-range per-prime kernel bound in #25 implies
E_k<=C sum_{p in F_k}1/p; that bound also follows by summing the
explicit positive kernel over all its supported dyadic scales,
without using any actual hit counts. Saturation E_k>=c/k therefore
forces sum_{p in F_k}1/p>=c'/k.

All p in F_k exceed P0=L^kappa, and p log p is increasing.
Consequently

    log Q_k = sum_{p in F_k} log p
            >= P0 log(P0) sum_{p in F_k} 1/p
            >= c' P0 log(P0)/k.                        (CRT-height)

Since k<=log log n+O(1) and log P0>=A*kappa*log log n,
the final quantity is at least c'' (log n)^(A*kappa).
This exceeds B log n for every fixed B>0 for sufficiently
large n. Thus the CRT modulus Q_k exceeds n^B for every
fixed B. This is stronger than an individual product-height
constraint, but not itself a contradiction.

For each assigned prime the actual congruence is

    n = a(p) mod p.

The least nonnegative simultaneous CRT residue R_k is therefore
EXACTLY n whenever Q_k>n. The compression ratio log Q_k/log n
must grow at least as a positive power of log n. Equivalently a
saturated slab yields a very large CRT encoding of a much smaller
integer with sparse positive owner offsets. The relaxed construction
in sections 1-3 imposes no requirement that this simultaneous
residue equal its nominal N.

A sharper formulation uses the actual minimum prime in the slab:
p>X^kappa and k<=log log X imply log p>kappa*exp(k), so one
may take P_min=max(P0, exp(kappa*exp(k))) in (CRT-height).
No claim is made that the CRT residue behaves randomly; it is
a deterministic number depending on correlated owner choices.

This leads to a precise alternative high-value target:
prove that a sparse greedy owner schedule satisfying the actual
common-integer congruences cannot exhibit this compression on
a divergent measure of slabs, or show that the additional
earlier-hit covering requirements force enough positive owner
weight. An upper bound on abstract capacity using only arithmetic
height and prime counts is ruled out by the construction.

A CRT uniqueness statement alone cannot finish this target:
a system of congruences with modulus exceeding n has at most
one representative in [1,n], but that representative can be n.
Nor is it valid to multiply probabilities over actual greedy
owners as if their residues were independent.

## 5. Test and formalization boundary

The finite regression verifies the local construction's integer
prime grouping, pairwise uniqueness, product height and activation
support for representative BigInt nominal heights. It also computes
the exact simultaneous CRT residue of selected assigned prime labels;
for actual greedy owner maps the residue equals n modulo the product,
and equals n when the product is greater than n. Artificial schedules
are checked as artificial; no assertion that all such schedules have
large CRT residues, or that no arithmetic realization is possible.
Executed exact BigInt regression: 5 artificial schedules with nominal
heights 2^64, 2^128, 2^256, 2^512, 2^1024; 419 owner groups and
2,450 distinct-prime assignments (counted across schedules). All
individual height, uniqueness and support checks passed. None of these
five particular synthetic schedules had CRT residue equal to its
nominal height; all residues were larger. Their modulus bit lengths
were 5,699, 5,591, 5,440, 5,066 and 4,346, respectively. Separately,
1,020 actual greedy maps (n=3..512, both conventions), 3,873 eligible
prime assignments and 769 cases with modulus exceeding n passed exact
CRT verification. These small examples test integer arithmetic and
illustrate the distinction between local and global feasibility; they
do not establish a statistical CRT compression bound. The synthetic
finite tests use smaller fixed scale cutoffs than the asymptotic model.
The finite test is not a proof of the prime asymptotic estimates.

The analytic barrier and CRT-height derivation above remain written.
No new Lean declarations, production pin changes, or pointwise solution.
Dependencies: merged #22 https://github.com/Svyable/erdos-460/pull/22 ;
merged #25 https://github.com/Svyable/erdos-460/pull/25 ;
PR #30 https://github.com/Svyable/erdos-460/pull/30 .
