# Owner profiles after deleting labels

## Scope and provenance

This module concerns one actual strict anchored endpoint. It imports the
unchanged `AcquisitionFixedPoint` ledger through `OwnerProfile`. It does
not assume a supply theorem, an average over endpoints, or a bound on the
full reciprocal cost. The unconditional divergence of Erdős #460 remains
open in this work.

The basic signed-slot determinant is concurrent work in #179, #184,
#194, #197 and #199. It is not claimed as a new result here. This increment
concentrates on the chronological envelope, the exact product over any
represented class cover, and **separation of normalized profiles after
deleting labels**. The executable witness is connected to the actual
greedy ledger in a separate Lean module. No historical-priority claim is
made for any finite statement.

Initial donor commit: `90310ba5d7c5933b4a55b19ce65422b48b4917cb` (#184).
The replay pins these source blobs, independently of later donor changes:

| Module | Git blob |
|---|---|
| AcquisitionFixedPoint | `8f72fe48981c6466fd41659726ad9fea33f56ea1` |
| SeedRetirement | `9d75bc4bc9282acefff5fa243ea87c29263f85be` |
| OwnerProfile | `38f63461ac707eb973dab39fa567548afcaed694` |

## Exact finite statements

Fix an actual ledger at endpoint n, a selected owner b, distinct prime
targets p and r, and b<tau(p). A target row is

    d(p,i) = n mod p + ip,       c(p,i) = floor(n/p)-i.

All cofactor witnesses are strict: i<floor(n/p). Their rows are at or
after b. Equality with b is already incompatible with the late target
when that target is p; the actual-history controls use strictly later
rows throughout.

For a represented pair (i,j), put

    e_p = d(p,i)-b,   e_r = d(r,j)-b,
    T(i,j) = |p e_r-r e_p|.

The Lean definition uses natural absolute difference, with no truncated
signed subtraction. The identity i+j0=i0+j expresses equality of signed
differences i-j=i0-j0. Under the row bounds, it implies
T(i,j)=T(i0,j0).

**Chronological determinant.** The determinant is nonzero. If it vanished,
coprimality of p and r would imply p|e_p, hence p|(n-b), which would acquire
p at b. For slots i,j<J, both scaled gaps are strictly below Jpr, so

    0 < T(i,j) < Jpr.

This envelope has no additive owner-height term. Nonvanishing and shift
invariance retain the actual row and late-owner hypotheses.

**Represented class product.** Let Q be the product of distinct prime
labels owned at b. Each label divides a p-cofactor and an r-cofactor at
some legal slot pair. Choose any list of legal representative pairs such
that every label's witnessed signed difference agrees with at least one
representative. If there are m representatives, then

    Q divides the product of their determinants.

If this representative list is nonempty and all its slots are below J,

    Q < (Jpr)^m.

Classes need not be disjoint as sets of available labels. The proof
combines each distinct prime only once into the product. It never
multiplies overlapping class label products as if those products were
coprime. Empty representative lists are excluded only from the strict
power inequality; the exact divisibility theorem includes them.

`cover_length_gt` therefore proves that Q>=(Jpr)^s forces every such
nonempty class cover to contain more than s representatives.

**Deleting labels.** Split the distinct bundle into lists `keep ++ drop`,
with at least one kept label. Suppose the kept slot profiles agree up to
one common additive translation. One representative covers all kept
labels; each deleted label contributes at most one additional
representative. The fully formal theorem
`punctured_profile_product_lt` gives

    Q < (Jpr)^(length(drop)+1).

The formal `normalized_profiles_differ` takes arbitrary normalization
constants u,v below all retained slot coordinates. If

    (Jpr)^(length(drop)+1) <= Q,

then some kept label q satisfies

    i(q)-u != j(q)-v.

Thus equal normalized profiles are excluded after deleting the stated
number of labels. The theorem does not assume the normalizing constants
are attained minima; it is stronger than that common application.

## Written counting corollary

This paragraph is a finite mathematical deduction, not a separately
Lean-certified cardinality adapter.

Fix one bundle of k distinct labels owned at b, present at every target
p in (P,2P]. Every target has a legal slot for every bundle label, all
slots lie in [0,J), and every target is unacquired at b. Set B=4JP^2.
For two different targets, Jpr<=B. If Q>=B^s with 1<=s<=k, keep any
m=k-s+1 labels and subtract the minimum retained coordinate from each
target's retained slot vector. The resulting vector determines the target
uniquely: equality would contradict `normalized_profiles_differ`, since
exactly s-1 labels were deleted.

There are J^m-(J-1)^m vectors in [0,J)^m with minimum zero. Hence

    number of targets <= J^(k-s+1)-(J-1)^(k-s+1)
                      <= (k-s+1) J^(k-s).

This conclusion requires the **same fixed owner bundle at all targets**.
It does not apply to a changing choice of labels, or to single-label
heavy reuse without a sufficient product threshold.

## Genuine-history counterexample

At n=2311, owner b=1 owns labels {2,3,5,7,11}, with product Q=2310.
The actual target acquisition times are tau(13)=62 and tau(17)=84.

| Label | 13-slot | 17-slot | 13-row | 17-row |
|---:|---:|---:|---:|---:|
| 2 | 1 | 1 | 23 | 33 |
| 3 | 0 | 0 | 10 | 16 |
| 5 | 2 | 0 | 36 | 16 |
| 7 | 2 | 2 | 36 | 50 |
| 11 | 1 | 3 | 23 | 67 |

Every row is strictly after b and before its target's acquisition, and
every cofactor is positive. These pairs occupy signed differences 0,2,-2,
with determinant magnitudes 42,400,484. Their product is divisible by
2310. But a single global budget is false:

    2310 > 4*13*17 = 884,
    2310 > 4*13*17+(17-13) = 888.

Taking P=9 and J=4 gives Q>=4JP^2=1296 and two actual target primes with
different normalized profiles, so the fixed-bundle hypotheses are
nonempty. This is a rowwise late-target fixture. It does not satisfy
#170's stronger condition tau(p)>2JP for every target.

`ShiftedProfileWitness.lean` checks a finite chronological prefix and
proves that its membership equals `Acquisition.selected` below the
prefix. `actual_counterexample_exists` uses the proved existence of the
actual ledger; the ownership values are conclusions, not assumptions.
The only numerical evaluator used in its proof terms is kernel `decide`.

## Comparison and the remaining implication

For just one target p, group the labels by their witnessed p-slot. Their
product divides the product of those positive owner gaps, each below Jp.
This one-target bound can beat the indiscriminate all-differences
envelope with 2J-1 representatives. The useful conclusion here depends
on the number of **represented** differences, and on the resulting
separation after labels are deleted. It is not a uniformly stronger
replacement for every owner-height or row-gap bound.

For the #170/#186 route, the unresolved statement is still an estimate
of the weighted Hall deficiency of the actual residual row-owner graph
at the same hypothesized bounded-full-cost endpoints. With X=log n,
row weights w_r from that reduction, owner capacities
c_b=X/(sqrt(log X)*b), and actual legal neighborhood N(A), the required
estimate is

    max over row subsets A of [sum(A,w)-sum(N(A),c)] = o(X).

The existing normalized demand is written Omega(X), subject to its
separately named analytic inputs. The finite theorems here do not prove
the displayed deficiency estimate, bound all varying owner bundles, or
transfer reciprocal prime mass to divergent reciprocal owner mass.
They also do not construct a bounded-full-cost sequence.

## Reproduction and evidence gates

    bash research/check-punctured-profile.sh

An installed compiler may be selected with `SHIFTED_PROFILE_LEAN`.
The replay checks Lean 4.36.0, exact donor blobs, warning-as-error
compilation of the complete five-module closure, all named transitive
axiom reports, four negative audit controls, separate `leanchecker`
processes for the two new modules, and the independent checker in normal
and optimized Python. Only propext, Classical.choice and Quot.sound
are allowed. No Mathlib dependency or full Lake build is claimed.

The independent checker reconstructs every strict history for n=2..300
by both gcd and prime ownership. It checks 18,842 nonempty target/owner
families, 29,340 active classes and 33,246 paired rows, including
overlapping label classes. The n=2311 and n=43 fixtures, duplicate-label,
late-target, equal-target, zero-cofactor and empty-window boundaries are
explicit. These counts are finite regression evidence, not asymptotic
information.

Current source certification is determined by the exact-head replay,
not by this document or by a donor's previously successful build. Keep
the work in draft until that replay succeeds. No merge or submission.
