# Different slot profiles on one actual owner

**Status:** the exact committed Lean proof source compiled on Lean4.36.0
with warnings fatal and all12 new named axiom reports standard-only.
Independent JavaScript and normal Python replay passed. The separate
leanchecker run, optimized Python run, full verification script and
remote exact-head workflow are still pending: repeated executor outages
interrupted the complete replay. Parent certification does not transfer.

This is an isolated child of [PR184](https://github.com/Svyable/erdos-460/pull/184),
pinned to `90310ba5d7c5933b4a55b19ce65422b48b4917cb`.
The parent bounds labels with identical slots. This extension permits a
different slot for every label and target, while keeping the actual ledger,
owner and integer endpoint. No density statement or sieve is used.

## Exact theorem

Let b<n be an actual selected owner at endpoint n. Let p<r be prime,
with b<tau(p). Fix J>=1. Let Q be the product of distinct prime labels
owned at b which each divide a cofactor from BOTH quotient windows:

    q | floor(n/p)-j_q,  q | floor(n/r)-k_q,
    0 <= j_q,k_q < J.

For actual rows the cofactors are positive and the owner precedes each row.
The formal bound also permits a zero cofactor at the boundary; it needs
j_q<=floor(n/p) and k_q<=floor(n/r). Then

    Q < (J p r + b(r-p))^(2J-1).

If every common label is at least B, then

    B^(number of labels) < (J p r + b(r-p))^(2J-1).

The two slot maps are independent. The theorem does not identify prime
labels with owners: all labels here may belong to this same owner.

## Proof

Write a=n mod p, c=n mod r and M=n-b. For any common label at slots j,k,
q divides M, floor(n/p)-j and floor(n/r)-k. Hence q divides

    D(j,k) = p c + b(r-p) + p r k - r a - p r j.

This expression depends only on the signed difference j-k. There are
2J-1 possible differences. Choose their canonical representatives
(j,k)=(max(h,0),max(-h,0)), where 1-J<=h<=J-1.

Each representative satisfies j,k<J. Both nonnegative sides of D are
strictly less than E=Jpr+b(r-p), so |D|<E. None is zero:
D=0 forces p to divide r(n-b), hence p divides n-b since p and r
are distinct primes. Actual selection of b would acquire p at b,
contradicting b<tau(p).

Each common prime divides one of these 2J-1 positive determinants.
Distinctness and primality make their product divide the product of the
determinants. That product is positive and strictly less than E^(2J-1).
This proves the bound without an assumption that slots match.

The Lean source expresses |A-B| as A-B+(B-A), so all arithmetic remains
in Nat. Named finite steps isolate nonvanishing, divisor transport,
invariance under equal signed difference, and the final actual-ledger
product/power bounds.

## Parameter range and value

For P<p<r<=2P and b<=2JP, elementary inequalities give

    E <= 6 J P^2,
    log Q < (2J-1)(2 log P + log(6J)).

This improves the trivial Q<=n-b bound when the displayed right side is
less than log(n-b). In #170's notation X=log n, J=floor((log X)^2),
there is a nonempty useful subrange

    4 X^(7/8) <= u=log P << X/J.

It is not uniformly sharper over the whole range u<=X/3.
No asymptotic improvement is claimed outside that stated comparison.

There is a further distinction between the complete common-label set and
one-label assignments. An assigned target has at most J labels, each below
p in the intended regime. The bound obtained by dividing log Q by log B
can exceed J. In that case the theorem does not improve assigned-row
overlap at all. The mechanism restricts dense common owner-label bundles;
it does not control sparse profiles or heavy reuse of a single label.

A generic Cauchy owner-energy argument is already present in PR155.
Merely appending that donor would not establish the missing arithmetic
estimate, so this PR makes no such promotion.

## Falsifiers and controls

The exponent cannot simply be removed. At the actual anchored endpoint
n=466, owner b=1 holds labels 3,5,31. Targets p=7 and r=13 are still
unacquired at b. With J=5 their common labels have slots

| q | slot for p=7 | slot for r=13 |
|---|---:|---:|
| 3 | 0 | 2 |
| 5 | 1 | 0 |
| 31 | 4 | 4 |

All six rows occur strictly after b. Their product is Q=465, while
E=5*7*13+(13-7)=461. Thus Q<E is false for differing profiles.
The new theorem retains its 2J-1 factors. This fixture does not belong
to the asymptotic high-block regime and is not used as asymptotic evidence.

Removing target lateness gives a zero factor at n=43,b=1,p=2,r=3.
Repeating the label31 twenty times in the n466 fixture defeats the bound,
so prime-list distinctness matters. J=0 yields an empty product1 and
cannot support the strict theorem. The neighboring endpoint467 destroys
the owner1 bundle; the checker tests the actual history anew.

## Computation and required verification

Independent JavaScript exact-integer replay passed 899 complete anchored
scans n=2..900, with target primes at most300 and J in {1,2,3,5,7}:

- 1,507,440 common-label pair bundles;
- 861,506 bundles with differing slots;
- 200,477 bundles containing several labels;
- positive determinants, exact product divisibility and the power bound.

The committed Python replay independently reconstructs each history by
both direct gcd selection and a prime-owner ledger. It checks the same
finite coverage plus the falsifiers. After the first executor recovery,
the new proof module and all three unchanged imported modules compiled
with warnings fatal on Lean4.36.0 (release commit
611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9). All12 new transitive axiom
reports use only propext, Classical.choice and Quot.sound; two have no
axioms. The normal Python replay also completed with exit0 and exactly
the same counts above. These are source-specific receipts. They do not
certify a detached exact-head checkout or the still-pending independent
leanchecker and optimized Python runs.

Required exact-head gate:

    bash research/check-owner-window.sh

It pins Lean4.36.0, builds the four-module dependency closure with warnings
fatal, requires all12 named transitive axiom reports and standard axioms
only, rejects four malformed/nonstandard audit controls, launches a
separate leanchecker replay, and runs Python normally and with -O.
No full Lake build or remote success is claimed until its run completes.
A local persistent build directory can be supplied as
OWNER_WINDOW_BUILD_DIR; create it first. This preserves the logs and
avoids the interrupted executor's fresh-temporary-directory issue.

## Exact remaining wall

The full weighted owner cover is still open on the SAME endpoints with
bounded FULL strict reciprocal cost. This pairwise theorem bounds neither
the total reused normalized load nor the maximum weighted Hall deficit.
#170's analytic supply remains a separate written input. A useful next
step must make profile restrictions pay an aggregate owner tariff in the
stated range, or discover a different mechanism controlling sparse reuse.

This is elementary determinant arithmetic applied to the actual ledger;
no literature-wide mathematical priority claim is made. No merge,
external registry, Palomar, or upstream submission is authorized here.
