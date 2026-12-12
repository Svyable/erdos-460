# Modular deadline obstruction and backward quotient shadow

Status: unconditional written finite theorem; Lean candidate pending exact-head CI.
Not a resolution of Erdős #460. No priority claim. Clean-room derivation preceded
repository inspection; subsequent comparison used main f1f50e81bb4cd59aa74103974ea60395b4770859
and draft #122 at 5b675c136e17baf956dd2b83e941c60b3bca85b7.

## Model and hypothesis ledger

n >= 2; anchor 0 selected; scan 1 <= a < n. Set A in the existing Finite.lean
Greedy true n A is the positive selected translates m=n-a, excluding n.
weight n A is the requested full truncated reciprocal sum S(n), including
the terminal translate 1. All conclusions below refer to one and the same n.
No density, average, primorial restriction, or endpoint substitution.

1. Suffix maximum. If m is selected then it is coprime to n and all earlier
   selected translates z>m. No integer x in (m,n] is coprime to n and to
   all those z. Indeed, such an x<n would have been selected by the rule
   and would then need to be coprime to itself, impossible for x>m>=1;
   x=n is excluded by the anchor. The converse holds for an admissible
   anchored set containing 1 and satisfying the maximum condition at each
   selected m: for any omitted x, take the largest selected m<x. All
   selected z>m are >x; if x were available it would contradict the
   maximum property. This is a written equivalence, not a new asymptotic
   bound.

2. Quotient shadow. For selected m=n-b and d>1 dividing m, every integer
   d*k in (m,n) shares a prime with m and so is omitted. The greedy rule
   supplies a prime q dividing d*k and an earlier selected value z>d*k
   (or the anchor n). That q cannot divide m, hence cannot divide d and
   must divide k. If k is prime, q=k, and its owner is strictly earlier
   than the corresponding offset a=n-d*k. In particular q<=a.
   This applies to the full quotient interval, not just quarter-rough rows.

3. Independent prime deadline. For p prime, call (p,a) a demand when
   0<a<n, p divides n-a, p does not divide n, and every prime q dividing
   n-a with q<=a equals p. If n-a is selected, p is claimed at a. Otherwise
   any blocking prime q divides a positive offset difference <=a and
   therefore equals p; the anchor cannot own p. Thus p has a positive
   owner c<=a. This applies both to every factor of a forced rough row
   and to the unique small factor of a non-rough row.

4. Modular capacity. Set rho_n(M)=1+((n-1) mod M). If M divides n-c with
   0<c<n, then rho_n(M)<=c. If distinct primes p,q share a positive owner
   c, their product divides n-c. For demands with deadlines a_p,a_q,
   sharing implies rho_n(p*q)<=min(a_p,a_q). The contrapositive is stronger
   than merely excluding p*q>=n: it excludes a product when the required
   congruence has no positive representative early enough.

5. Same-endpoint clique bound. Build a graph on distinct demanded primes,
   joining p,q if rho_n(p*q)>min(a_p,a_q). For every clique Q,
   S(n) >= sum_{p in Q} 1/a_p. Proof: choose the actual positive owner for
   each prime. Edges force injectivity, and c_p<=a_p gives 1/c_p>=1/a_p.
   Sum only over those selected offsets. Since no prime owns the selected
   terminal translate 1, one may add 1/(n-1) to this lower bound
   (this terminal strengthening is written and computational, not a
   separately audited Lean declaration).

6. Rough comparison. Pick one representative prime from each forced
   nonterminal rough row a. Its prime p>a has no earlier occurrence,
   so the earliest demand deadline is a. Two such representatives
   are incompatible: sharing before the earlier deadline would give a
   second occurrence of the later representative at offset difference
   strictly smaller than that prime. A demanded prime not dividing any
   forced row is also incompatible with all these representatives:
   any shared owner would have to be exactly that forced row, contrary
   to the factor exclusion. Consequently the clique bound can contain
   the complete forced rough mass, including terminal 1 separately,
   plus a nonnegative proper contribution. It need not be strictly
   stronger at every endpoint. At n=8 it captures the complete S(n),
   including the non-rough owner of 3 at offset 5.

## Genuine falsifiers and controls

Independent full gcd and factor-event scans agree for n=2,...,240,
including exact rational sums. No assert statement is used in replay,
so optimization cannot disable the checks.

* n=8, selected [0,1,3,5,7]: m=3 at b=5, d=3, prime quotient 2 at
  a=2. Prime 2 is already anchored. An unconditional ban on prime
  quotient shadows fails.
* n=19, selected [0,1,2,6,8,12,14,18]: prime 2 at shadow (b,d,a)=(12,7,5)
  and prime 3 at (14,5,4) share the positive owner c=1 (translate 18).
  Distinct-prime obligations alone are not distinct selected weights.
* n=20, selected [0,1,3,7,9,11,13,19]: b=11, m=9, d=3, a=5.
  Translate 15 has only the earlier witness 5, anchored at 0.
  Requiring a witness smaller than the delayed divisor is false.
* n=11: deadlines for 2 and 3 are 1 and 2; their product 6<n but
  rho_11(6)=5>1. Hence modular exclusion works below the product cutoff.
* n=2 terminal boundary; rho_12(6)=6, NOT zero; rho_5(6)=5 is the
  excluded translate-zero boundary.

The replay finds the first endpoints for these precise falsifiers,
not just witnesses at hand-picked n.

## Analytic wall and next flip (written only)

Let D_n(p) be the earliest valid independent demand deadline, if any.
Define K(n) as the maximum sum 1/D_n(p) over cliques of the modular
incompatibility graph, plus 1/(n-1). It is determined solely by n.
The finite theorem gives K(n)<=S(n). A sufficient unconditional next
flip is: for every C>0, some N works for every n>=N with K(n)>C.
A bounded K(n_j) would only kill this lower-bound route, not #460.
Do not assert a uniform estimate from the finite replay.

The two cheapest capacity estimates cannot by themselves supply the
missing divergence from small-prime demands. For a non-rough demand
p<=a_p, hence a normalized log-product charge is bounded by
sum_{p<=n} log(p)/(p log n)=O(1), by the elementary Chebyshev prime
bound and partial summation. Similarly, restricting to p>sqrt(n) and
a_p>=p gives sum 1/p=O(1) over that band. Rough deadlines can be smaller
than p and are not subject to these statements. The new residue graph
must do real work among smaller primes; multiplying a constant bound
by a heuristic factor is not a proof.

A sharper compatible-group necessary condition is that for every
group G sharing one positive owner, rho_n(product_{p in G} p) is at
most the minimum of all deadlines in G. It follows by unique
factorization; the pairwise graph is a relaxation. This higher-order
condition is written only. An integer covering/partition lower bound
using these exact residues may improve K but still needs a pointwise
arithmetic estimate at actual n.

The converse attack must construct strictly increasing integer n_j with
the whole S(n_j) bounded, accounting for CRT height and the full tail.
No such sequence is produced here. No upstream or registry submission.

## Reproduction

At the exact PR head, with the existing pinned Lean/Mathlib 4.36.0:
    lake build Finite
    lake env lean -DwarningAsError=true research/modular-deadline/ModularDeadline.lean
    python3 research/modular-deadline/replay.py
    python3 -O research/modular-deadline/replay.py

The eight print-axiom targets are inspected by the dedicated workflow.
Python replay was run independently in the authoring environment;
Lean exit status and transitive axioms require the workflow result.
