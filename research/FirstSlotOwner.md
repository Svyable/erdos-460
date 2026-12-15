# First-slot owner graph: remove the slot-profile variable

Status: WRITTEN same-endpoint analytic reduction; its analytic premises are
not Lean-certified. The companion FirstSlotOwner.lean contains candidate finite proofs on the
actual acquisition ledger; source existence alone is not a compiler receipt. No unconditional divergence
or mathematical priority is claimed.

## 1. Define the smaller graph afresh

Let X=log n, fix A>=1, Z=X^A, R=floor(X^(1/4)), F=ceil(X^5).
Use complete dyadic blocks (P,2P] with u=log P>=4X^(7/8) and
2P<=n^(1/3), as in AllEndpointSeedRetirement.md. At this SAME n, use

    d_p=n mod p, c_p=floor(n/p), H=2P, w_p=u log Z/p.

Define G0(n,P) to be primes p in the block with p not dividing n,
tau(p)>2P, c_p Z-rough and coprime to n, and every positive earlier
prime blocker label q of d_p satisfying q<p/R. These are the actual strict anchored
ledger's rows and owners.

This is a fresh J=1 specialization with re-normalized weight.
It is NOT deletion of all but the first slot while retaining the old
weight (u log Z/J)/p. It also uses the correct new deadline2P rather
than silently retaining2JP.

## 2. Written uniform supply, with explicit inputs

The following consequences are conditional on the written analytic
estimates in parent PR170 / its PR95 donor. They require independent
analytic review. All estimates below are at each fixed n, uniform in
the displayed P range; they never average over endpoints.

The parent's first-moment, one-dimensional cofactor sieve gives

    sum_{P<p<=2P, c_p Z-rough} 1/p
      ~ (e^(-gamma) log2)/(u log Z).

This is only the first moment. It needs no theorem asserting many rough
slots for each target p, no pair correlation and no second-moment estimate.
For the relative o(1), choose the fixed sieve level s0(epsilon) after
fixing an arbitrary tolerance epsilon, then take n sufficiently large,
then decrease epsilon. A single permanently fixed s0 does not give o(1).

Every discarded part is small on this first-moment scale:

(a) Target primes dividing n have reciprocal mass <=X/(Pu).
After multiplication by u log Z this is <=X log Z/P=o(1).

(b) From now on restrict to the remaining target primes p not dividing n;
thus a seed divisor of c_p divides the positive remainder d_p. For seed
labels q|n, use the parent's small-modulus bound with
B(P)=exp(kappa*u^3/X^2), and the elementary positive progression count
for q>B(P). With K0=ceil(X/u), contaminated rough-row mass is

    O( X/(u Z (log Z)^2) + K0 X/(B(P) log B(P)) ).

After multiplication by u log Z this is

    O( X/(Z log Z) + X^2 log Z/(B(P) log B(P)) ) = o(1).

The first term tends to0 even at A=1. The second is exponentially small
because log B(P)>=constant*X^(5/8).

(c) Re-evaluate the parent's localized selected-owner upper estimate with
J=1 and H=2P. Write K=ceil(X/log(P/R))=O(X/u), and

    S_loc=O(X^2 (log X)^2/u^4).

The union of remaining nonseed early targets and targets with a positive comparable blocker
q>=p/R has mass

    B_bad <= (1+2K) 2 R K (1/F+S_loc)
           = O(X^(17/4)(log X)^2/u^6 + X^(-11/4)/u^2).

Therefore

    u log Z B_bad
      = O_A(X^-1/8 (log X)^3 + X^(-11/4)log X/u) = o(1),

uniformly at u>=4X^(7/8). The selected-owner support with H=2P is a subset of the parent's
support with H=2JP, with the same lower cutoff P/(RF) and the same
condition Pminus(n-b)<=F*b. Thus its written S_loc upper bound applies
directly. No new uniformity range is required: in a fresh proof the
least-prime blocks still have v=u+O(log X), v>=X^(7/8), v<X/2 and
log F=o(v^3/X^2). This does not turn the parent estimate into a Lean theorem.

Thus each block has sum_{p in G0}1/p >=c_A/(u log Z), for n sufficiently
large under these inputs. There are Theta(X) complete blocks, and hence

    D0(n)=sum_P sum_{p in G0(n,P)} w_p >>_A X.

This retains the full normalized demand at the very same endpoints.

## 3. Exact arithmetic of the first-slot graph

For every retained p there is an actual earlier positive owner b=tau(q)
with q dividing c_p. The canonical predecessor lemma proves this from
roughness, seed removal and target lateness. Chronology now gives

    0<b<d_p<p.

For any prime q owned at b, q!=p, and b<=d_p, the actual incidence
q|n-b yields the exact equivalence

    q | floor(n/p)   iff   q | d_p-b.

Indeed n-b=p*floor(n/p)+(d_p-b), and q is coprime to p.
Thus the legal-label graph is the actual divisor graph of the SHORT
positive residual d_p-b, intersected with primes owned at b.

If 0<b<d_p and Q is the product of distinct legal owned labels on this ONE
row, then

    Q | d_p-b,           Q<=d_p-b<p-b.

For n61,p11,b1, label5 gives equality Q=d_p-b=5.
This short residual cap is stronger than the two-target determinant
envelope in this first-slot graph. A shared bundle for two target primes
obeys both one-row caps. There is no slot-difference partition at all.

## 4. Weighted retirement transfers after re-normalization

At one offset d<2P, there are at most X/u target primes in the block
dividing n-d. A fixed actual label q owned at b hits at most(2P-b)/q
positive offsets. Consequently its whole normalized block incidence is

    <=(u log Z/P)*(X/u)*(2P/q)=2X log Z/q.

For q<=B(P), the parent's single-slot sieve bound gives O(1/q).
These are exactly the normalized per-label upper bounds used by the
previous far-label retirement argument, so that proof can be rerun on
G0 without changing endpoints or duplicating owner costs. In particular
the elementary far incidence estimate O(X^3 W(n)/F_far) remains valid.
Choosing F_far=X^2 log X retires o(X) on bounded-FULL-cost sequences.

Sharper inherited tariffs require their own explicit dependency check.
No retirement estimate licenses replacing actual owner neighborhoods by
a relaxed graph.

## 5. Exact unresolved implication

For owner capacities a_b=X/(sqrt(log X)*b), use the actual legal owner
neighborhood N(p) from section3. The sufficient arithmetic wall is

    max_B [sum_{p: N(p) subset B} w_p - sum_{b in B} a_b]_+ = o(X)

for each fixed C, along every sequence n_k tending to infinity with
W(n_k)<=C, where W is the FULL strict anchored cost.
All blocks and the one capacity per actual owner are at the SAME n.
Equivalently, a legal fractional assignment of these rows with total
positive excess o(X) would suffice, by the classical weighted Hall /
max-flow reduction.

The one-slot supply is WRITTEN conditional on the stated analytic inputs.
The maximum cut estimate above remains OPEN. The all-owner cut is already
large under a hypothetical bounded-cost sequence plus supply; restating
that fact does not prove impossibility. Heavy reuse of a single label
across many target primes is still the central arithmetic obstruction.

## 6. Certification boundary and donors

- AcquisitionFixedPoint.lean: exact strict anchored ledger and greedy
  equivalence, with full reciprocal cost support.
- SeedRetirement.lean: actual cofactor predecessor, seed/positive
  classification and progression count.
- OwnerProfile.lean: distinct-prime product divisibility donor.
- FirstSlotOwner.lean: finite first-slot incidence/short-residual bridge.
- First-moment sieve, localized owner estimate, asymptotic row supply,
  fractional flow equality and the final cut estimate are not asserted
  by the finite Lean module.

This removes an avoidable profile variable from the research target.
It does not transfer the donor's proof status to an analytic conclusion.

## 7. Exact finite verification gate

Reproduce with bash research/check-first-slot-owner.sh. The dedicated
workflow compiles the complete four-module core dependency chain on
Lean4.36.0, warnings fatal, checks sixteen named extension axiom reports
against propext/Classical.choice/Quot.sound, rejects proof admissions,
and runs the independent gcd-history controls normally and with -O.
A real positive fiber at n61 attains the <= bound. Kernel falsifiers
cover a strict inequality in place of <=, duplicate labels, zero first
remainder, and cancellation of an already-owned target at n43.

The pure finite block and the written analytic reduction retain separate
verification status. No new axiom asserts the missing weighted cut bound.
