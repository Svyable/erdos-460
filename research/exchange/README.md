# Finite endpoint exchange arithmetic

This lane concerns finite pairwise-coprime endpoint sets. Its weighted-exchange application belongs to the extremal problem associated with Erdős #1210. The greedy scan in #460 is not assumed to maximize reciprocal weight.

## Exact specification

Fix an integer n. A selected set is a predicate A on natural numbers with every selected endpoint x in 1 <= x < n and gcd(x,y)=1 for distinct selected endpoints. Such a predicate describes a finite set because its support is contained in that interval.

For a missing endpoint m, put a=n-m. The core file calls m rough when every nontrivial divisor d of m is greater than a. For positive m this is mathematically equivalent to the usual prime-factor definition. The Lean transport to Finite.lean's prime-based Erdos460.Rough is not included here.

For an insertion family R, the replacement retains precisely those x in A coprime to every member of R, then inserts R. Shared blockers are removed once.

## The arithmetic conclusions

1. If p divides m and x, p>a, and m and x are distinct endpoints below n, then a+p <= n-x.
2. Consequently, any actual conflict x with a rough missing m has n-x > 2a.
3. A family of rough endpoints is pairwise coprime, and simultaneous deletion/insertion preserves admissibility.
4. A nontrivial divisor belongs to at most one selected endpoint. In particular the gcd(m,x) labels of different blockers cannot coincide.
5. An explicit TwoFactorSupport(m,p,q) certificate forces at most two distinct blockers. The certificate requires p,q >= 2 and every nontrivial divisor of m to be divisible by p or q.
6. If b,c are offsets of two actual blockers, then a(b+c) < bc. With a,b,c positive this is the denominator-cleared inequality 1/b+1/c < 1/a.
7. A rough endpoint is coprime to the anchor n and to every earlier endpoint x with m<x<=n. This is the genuine greedy compatibility bridge. It is standard forced-rough structure, already present in the repository's Finite.rough_forced theorem; no novelty is claimed for that bridge.

Blocker.lean contains only Lean core imports. Its proof status is determined by the workflow at the submitted commit, not by this note.

## What remains outside the core proof

- Transport from the repository's Finset representation and prime-based Rough to the core predicate model.
- Derivation of TwoFactorSupport from a bound of two distinct prime factors.
- The real/rational finite-sum accounting needed to deduce the full weighted-extremizer containment theorem.
- Any conclusion that the replacement is itself a greedy set. Admissibility alone does not supply this conclusion.
- Any bound forcing the #460 weighted owner cover to fail on the same exceptional endpoints.
- Mathematical priority clearance. These finite arguments have not been certified as new literature results.

The full quantitative written exchange target is: for any admissible A and rough insertion family R, there is an admissible B with

    w(B)-w(A) >= sum_{m in R\A} [1/(n-m) - sum_{p|m, p prime} 1/(n-m+p)].

For one missing m, choose a common prime p for each conflicting selected x. Pairwise coprimality makes that choice injective across x; the whole-prime gap bounds its removal cost by 1/(n-m+p). Rough insertions are mutually coprime. Summing budgets can overcount a shared removed endpoint, which makes the resulting lower bound weaker and remains valid. The general real-valued inequality is a written argument here, not a theorem certified by Blocker.lean.

## Exact falsifiers

### Roughness is necessary for the two-blocker gain

Keep m=6 and A={3,4} fixed.

- n=7: m is rough at offset 1. Replacing A by {m} changes weight by 1-1/4-1/3 = 5/12.
- n=10: m is not rough at offset 4. The change becomes 1/4-1/7-1/6 = -5/84.

Both A sets are admissible. Only the roughness hypothesis changes.

### Pairwise coprimality is necessary for unique blocker ownership

At n=7, m=6, the non-admissible set A={2,3,4} has three blockers with gcd labels 2,3,2. A repeated divisor can pay for multiple conflicts if the selected set is not pairwise coprime.

### Roughness alone does not guarantee profitable exchange

Let

    n = 30031, m = 30030,
    A = {30028,30027,30025,30023,30019,30017}.

The missing endpoint m is rough at offset 1. The six selected endpoints are pairwise coprime and all conflict with m. Their offsets are 3,4,6,8,12,14, so

    w(A) = 1/3+1/4+1/6+1/8+1/12+1/14 = 173/168 > 1 = w({m}).

Replacing all six loses 5/168. The distinct prime costs 2,3,5,7,11,13 attain the prime-cost budget exactly. This kills any promotion from roughness alone to a positive exchange gain. It does not, by itself, prove that a full greedy set fails to maximize weight.

### Shared blockers must be deleted once

At n=35, the rough endpoints 33 and 34 both conflict with the admissible selected singleton {6}. Simultaneous insertion deletes endpoint 6 only once.

### Strict boundary

The weak bounds b,c >= 2a would allow a=1,b=c=2 and equality a(b+c)=bc. The proved strict displacement is needed for a strict gain.

## Reproducible checks

Run:

    node research/exchange/check.mjs

The checker uses the original gcd arithmetic, direct all-divisor roughness, complete enumeration of all admissible sets for 2<=n<=18, and exact BigInt weights after scaling by a common multiple of the denominators. It checks actual replacements and independently computes maximizing sets; it does not assume the exchange conclusion.

Observed orchestration-runtime execution:

- 4,746 admissible sets.
- 10,569 rough insertions and 3,240 actual conflicts.
- 808 two-blocker numerator cases.
- 4,746 simultaneous replacement checks.
- 17 maximizing sets.
- 245 anchor/earlier-prefix compatibility checks.
- One roughness perturbation pair, two hypothesis/boundary nulls, one shared-blocker fixture, and the six-blocker negative-gain fixture.

All passed. These are finite regression checks, not a substitute for proof. Every rough endpoint in the n<=18 enumeration has at most two distinct prime factors; the separate n=30031 fixture is essential for testing behavior outside that class.

The standalone source is the same JavaScript function executed by the orchestration runtime. CI should replay it using Node. check-evidence.json records the observed finite counts.
