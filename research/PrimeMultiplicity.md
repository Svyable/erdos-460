# Prime multiplicity: one global retirement and a denser residual

## Status and scope
The finite source is a Lean candidate until the exact-source gate passes.
The written proofs below are unconditional finite arithmetic. Conversion to
real logarithms and asymptotic supply remain written. No divergence theorem,
bounded full-cost sequence, or historical priority claim is made.

This extends PrimeTicket.lean at 1519e60791a747f89595b2ae55132aa4cf24e5dc.
That source gives one maximum ticket per owner and a written K-per-owner
consequence. The new inventory is indexed by distinct PRIME LABELS: arbitrarily
many listed labels may belong to the same actual owner.

## Exact finite bound

Write L(t)=floor(log_2 t). Fix n>0, R>0, Z>=R, and distinct prime labels q.
For each q give a list of at most K legal rows (p,j) from ANY target blocks.
Every listed row obeys Legal n Z R tau (p,j) q, p<=n, and

    p*w(p,j) <= D*L(p),

where D and w are nonnegative integers. Then

    R sum_q sum_{rows at q} w(p,j) <= 8 D K L(n).

Lists may overlap, and repeated incidences inside a list count against K.
There is no distinct-owner premise and no bounded reciprocal-cost premise.

Proof: the parent ticket_floor inequality gives
n R w <= 8 D floor(n/q)L(q) for each incidence. Sum at most K incidences
for each q, then apply the parent's elementary distinct-prime divisor budget
sum_q floor(n/q)L(q)<=nL(n). Cancel n. This is a global sum; no fresh allowance
is introduced for another prime block.

heavy_label_residual splits any full label inventory at fibre length K.
The total mass satisfies

    R*(total mass) <= 8 D K L(n) + R*(mass at labels used more than K times).

All these inequalities are derived from actual legal incidence hypotheses.
The hypotheses do not include the analytic candidate supply.

## Written normalized consequence

Use X=log n, J=floor((log X)^2), R=floor(X^(1/4)), and real Z=X^A,
for fixed A>=1 and sufficiently large n that J,R>0 and Z>1. The Nat Legal
cutoff is floor(Z): for an integer prime q, q>Z is equivalent to q>floor(Z).
In the target range floor(Z)>=R.

For the finite set of target primes p, choose a positive integer D divisible
by every p and set w(p,j)=D*L(p)/p. These are exact integer weights; no
irrational logarithmic weight is cleared by a denominator. The finite
inequality divided by D gives

    R sum_{charged rows} L(p)/p <= 8 K L(n).

For row mass (log P)(log Z)/(Jp), with P<p<=2P, use
log P<=log p<=2(log 2)L(p). Multiply the preceding rational inequality by
2(log 2)(log Z)/J and use (log 2)L(n)<=X to obtain

    low-multiplicity mass <= 16 K (log Z) X/(J R).

Thus K=o(RJ/log Z) makes this o(X), pointwise at the same n.
For example K=floor(X^(1/8)) has this property for every fixed A>=1.

Conditional on the WRITTEN Omega(X) row supply, every supported assignment
therefore places Omega(X) mass on prime labels reused more than K times.
This is sharper than concentration at owners: a single owner may hold many
labels, and that alone cannot evade this bound.

For q>J and valid slots j<J and j<n/p, a fixed target p has at most one
eligible slot in the q-fibre. Indeed q divides the difference of any two
such slot indices, which has absolute value less than J.
label_fibre_distinct_targets certifies this projection for duplicate-free
row lists with those valid-slot hypotheses. In these fibres, a label used
more than K times therefore meets more than K DISTINCT target primes;
no factor J is lost.

## Written iterative pruning bridge

Start from a finite duplicate-free inventory of rows with nonempty legal
neighborhoods and the stated valid-slot hypotheses. Repeatedly choose an
incident legal label with at most K surviving rows. Delete that label and
every surviving row incident to it. Charge each row only when first deleted,
and continue until no such incident label remains. Each chosen label is
used once and gets at most K charges. The single global bound above pays ALL
deleted mass, independently of the number of steps. A surviving row retains
all its original legal neighbors, because it would have been deleted when
any of those labels was deleted.

Under the written supply and stated K choice, a residual Omega(X) family
remains in which every incident legal label meets more than K surviving
rows, hence more than K distinct target primes.

The iterative graph algorithm and its mass accounting are written here,
not asserted as additional Lean declarations. The finite
multiplicity inequality applies to its resulting legal deletion inventory.

## A backward-transfer shortcut is false

The independent actual scan at n=360 gives tau(7)=17 and tau(47)=313.
Take (P,J,H,Z,R)=(32,3,192,5,5) and row (47,0). Its offset is 31 and mark 329
is 7*47. The cofactor 7 is 5-rough and coprime to 360. The COMPLETE legal label
neighborhood is {7}, with actual owner {17}; target 47 remains unacquired
through H=192.

The only positive backward 7-hits before owner 17 are 10 and 3. Every actual
earlier blocker of either hit has owner 0. At 10 the earlier blocker primes
are 2 and 5; at 3 it is 3. Consequently rough forward demand does not force a
positive backward predecessor, even with this finite late-target window.

RoughShadowControl.lean transports an exact finite prefix certificate to
the unchanged Greedy/Ledger definition. Its tests independently run the
literal gcd scan, the adjacent endpoint, and the unanchored perturbation.
This is NOT a bounded-cost sequence or a test of every asymptotic range
condition in the seed-retirement program.

## Exact remaining wall

The global multiplicity bound narrows the residual arithmetic problem.
It does not bound repeated load at the remaining highly reused labels,
nor the total cost of their shared owner marks. The same-endpoint weighted
owner-cut deficit must still be o(log n) on every hypothetical unbounded
bounded-full-cost sequence. No density-one substitute is used.

Reproduce with bash research/check-prime-multiplicity.sh.
The dedicated gate compiles the full six-module dependency closure on
Lean 4.36.0, treats warnings as errors, audits 20 named new declarations and
all printed imported axioms, and runs independent Python controls both
normally and with assertions disabled.
