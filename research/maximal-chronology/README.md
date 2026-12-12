# Chronology is indispensable: bounded full unordered packings on
# endpoints with divergent forward greedy weight

**FALSIFIER of the unordered-maximal relaxation, not Erdős #460.**
Written analytic construction, exact finite Lean theorems, independent
computational replay. No priority claim or external submission.

Clean-room first pass: derived the prefix-residue rule, considered
global maximality with exact prime divisibility, then constructed the
prime-only packing and the positive shifted-wheel obstruction. Only
after obtaining the construction and smallest witness did we open
PRs #111 and #122. Base main f1f50e81bb4cd59aa74103974ea60395b4770859,
Lean 4.36.0.

## 1. Exact convention, prefix sanity, and what the relaxation forgets

For n>=2, select 0 as an unweighted anchor; scan a=1,...,n-1 in
increasing order. A positive offset is selected iff gcd(n-a,n-b)=1
for every already-selected b<a including 0. Denote the selected
positive offsets by B(n) and S(n)=sum_{a in B(n)} 1/a.
All comparisons below retain this strict cutoff and anchor.

If n,m>D and n mod p=m mod p for every prime p<=D, then the
forward prefixes through D coincide. Indeed for 0<=b<a<=D, a
common prime of n-a and n-b must divide a-b, so is <=D. Thus
the conflict predicate, including the anchor, is determined
by these residues, and induction in a gives identical decisions.
A prefix CRT construction therefore does NOT control the full
weight: it only controls the range whose residues were fixed.

A globally maximal admissible packing is a subset of the same
strict positive offsets, with pairwise coprime marks, each coprime
to n, such that every other anchor-eligible mark shares a prime
with one of its selected marks. It has actual integer endpoint
divisibility, unique ownership of each used prime, and exact
local and global product-height constraints. It forgets the
requirement that the conflicting owner must occur EARLIER.
If that earlier-owner condition is imposed, the relaxation is
not a relaxation at all: membership is exactly the forward
greedy recurrence. The distinction is essential.

## 2. Exact comparator at each actual endpoint

Define A(n) by its marks:
    {1} union {p : p<n prime, p does not divide n}.
Equivalently the positive offsets are n-1 and n-p for the indicated
primes (n>=2). Let
    V(n)=1/(n-1)+sum_{p<n prime, p not dividing n} 1/(n-p).

All marks are admissible. If a valid unselected mark m=n-a
is anchor-eligible then it is composite; choose a prime p|m.
The packing contains p, and p<m. Its owner offset b=n-p>a,
so it covers the missing mark, but strictly later in the
forward scan. Every packing blocker of that missing mark is
later: no unit blocks anything and a larger prime mark
cannot divide the smaller positive mark.

This also identifies A(n) as a genuine greedy scan in the
opposite order, at the SAME integer and with the SAME anchor
and cutoff. It is only a comparator, not a redefinition of
S(n). The original forward recurrence fails at every missing
anchor-eligible composite.

## 3. Necessary constraint on bounded forward histories

Suppose h>=1 and every prime <=Y divides n+h. For any prime
h<p<=Y with p<n+h, put a=p-h. This is a strict positive offset.
If q<=a is a prime divisor of n-a, then q divides both n+h and
n+h-p, hence q|p. But q<p. Contradiction. Therefore all
prime factors of n-a exceed a; this offset is forced in the
actual forward scan.

In particular, S(n)<=C entails for EVERY such h,Y
    sum_{h<p<=Y, p<n+h} 1/(p-h) <= C.                (1)
This is a simultaneous constraint on the actual endpoint, not
a statement about averaged endpoint weights. For h=1 and
Y<n+1, a growing wheel on n+1 contradicts bounded S by the
divergence of prime reciprocals. This alone cannot contradict
bounded S uniformly: e.g. at n=P(Y), the shift h=0 does not
satisfy the positive-shift hypothesis, and any positive shift
retaining the entire wheel is a multiple of P(Y). These
observations are not a boundedness claim for the primorials.

If additionally 2p<n+h, the mark n+h-p is a multiple of p
strictly greater than p, so is composite and missing from A(n).
This gives a simultaneous forward-versus-unordered separation
on every such offset, with no use of spacing, blocker reuse,
or a conjectured prime distribution at the given n.

## 4. Explicit unbounded endpoints with bounded ENTIRE comparator
##    weight and divergent actual S(n)

**Written analytic input:** the classical Brun--Titchmarsh upper
bound in its usual initial-interval form: for reduced residue r
mod q and x>q,
    pi(x;q,r) <= 2x/(phi(q) log(x/q)).
Also use divergence of the sum of prime reciprocals (Euler).
These are unconditional classical results, not Lean-proved here.

Set Y_j=j+2, Q_j=P(Y_j), n_0=1. Recursively set
    N_j=max(2^(8 Q_j^2), n_{j-1}+1).
Define n_j to be the LEAST integer in (N_j,2N_j] with
    n_j congruent to -1 mod Q_j,   V(n_j)<=52.
This is a computable, finite search (trial primality, gcd, exact
rational summation). The bound below proves existence in the
specified finite interval, so the recursion terminates; there
is no unbounded search with an assumed stopping condition.
These endpoints are strictly increasing, with explicit
height bracket N_j<n_j<=2N_j.

Fix Q=Q_j, N=N_j, and average ONLY V(n) over the finite
cohort n in (N,2N] congruent to -1 mod Q. Its cardinality
M is >=N/Q-1>=N/(2Q). We have N>=Q^2, N/2>Y_j and
log N>=Q^2>= (Q/phi(Q)) H_Q, where H_Q=sum_{a=1}^Q 1/a.

For 1<=a<=floor(N/2), the mark n-a>N/2 is not the unit.
If gcd(a+1,Q)>1 it cannot be prime, since it has a prime
divisor of Q <=Y_j. For a reduced class -1-a, the number
of possible prime marks at this offset is at most
    pi(2N;Q,-1-a) <= 4N/(phi(Q) log(2N/Q))
                  <= 8N/(phi(Q) log N).
The condition that the prime not divide n only decreases
this count. Dividing by M bounds its probability in the
finite cohort by 16Q/(phi(Q) log N).

The harmonic sum of allowed offsets satisfies
    sum_{1<=a<=N/2, gcd(a+1,Q)=1} 1/a
        <= H_Q + (phi(Q)/Q) (1+log N)
        <= 3 (phi(Q)/Q) log N.
Indeed the first Q offsets cost at most H_Q; each subsequent
complete or partial block (kQ,(k+1)Q] has at most phi(Q)
allowed residues and weight at most phi(Q)/(kQ). The final
inequality follows from log N>= (Q/phi(Q)) H_Q and log N>=1.

Summing the preceding one-offset bound gives mean cost <=48
over a<=N/2. For a>N/2, the ENTIRE remaining comparator cost
is <=4 pointwise: there are at most n-1<=2N possible offsets,
each of weight <2/N, including the unit offset. Thus the
finite cohort mean is <=52, so the least qualifying n_j
exists. The upper bound controls the complete strict sum V,
not just a cheap CRT prefix.

On the very same n_j, every prime p<=Y_j divides n_j+1.
Since n_j+1>2Y_j, Section 3 with h=1 forces a=p-1 in
the forward scan and excludes it from the prime packing.
Consequently
    V(n_j)<=52,          S(n_j)>=sum_{p<=Y_j} 1/(p-1) -> infinity.

This is an unconditional counterexample to any claim that
all globally maximal admissible packings must have divergent
reciprocal weight, even when the marks and prime ownership
are actual and the complete tail is accounted for. It also
rules out a uniform additive or multiplicative approximation
of the original forward greedy weight by arbitrary maximal
packing cost. Averaging was used only to select an explicit
finite comparator witness, NEVER to infer pointwise divergence
or boundedness of the original S. In fact S diverges on the
constructed sequence. The exact Erdős #460 alternatives remain
unresolved.

## 5. Minimum witness and surviving finite theorem

n=5: the actual forward offsets are {1,2,4}, marks {4,3,1};
the maximal prime packing has offsets {2,3,4}, marks {3,2,1}.
Their weights are 7/4 and 13/12. The missing offset a=1
has mark 4 and no anchor or earlier packing blocker; its
packing prime 2 occurs at b=3. This is the smallest witness:
for 2<=n<=4 every positive mark is prime or 1, so the
two scans coincide. Lean certifies the n=5 difference and
the absence of any smaller difference for every valid Scan.

## 6. Comparison after first pass

Read #111 exact head 4f3bfa490424ed1583428e233284e1d6a54e70de
(QuarterRough.lean) and #122 exact head
5b675c136e17baf956dd2b83e941c60b3bca85b7
(OwnerWheel.lean). #111 uses actual earlier ownership for
quarter-rough rejection and its cubic-band uniqueness. #122
adds the owner wheel's spacing of 12 and twin-cofactor
conditions, and exhibits the actual P(19) owner 31 rejecting
89 and 149. Neither assumes unordered coverage suffices.
Our result adds a full-tail, actual-endpoint obstruction to
dropping chronology before applying any spacing/product
bound. All prime labels in the comparator divide real marks;
its missing forced offsets cannot have any earlier blocker.
This does NOT falsify either PR's correctly causal statements,
nor estimate the remaining weighted causal reuse below the
cubic cutoff. The shifted wheel alone is related to the later
#123 signed-wheel proof (noticed during comparison); the new
construction combines it with an explicitly bounded entire
maximal packing on the same integer endpoints. No claim of
mathematical priority. No forced T or lower+deep split is used.

## 7. Certification and replay

Chronology.lean imports main's exact core Delay.lean. Ten named
standard-axiom audits, warnings fatal, independent leanchecker,
no admissions. Finite theorem separates genuine reverse greedy
from forward greedy, proves actual late coverage, rules out
early coverage, verifies shifted rough selection and absence
from packing, and establishes minimality n=5. It does not
formalize Brun--Titchmarsh, the prime harmonic divergence, or
the enormous explicit endpoint search. The prefix sanity
argument is written (the arithmetic prefix principle was not
re-formalized).

replay.py compares forward and reverse direct gcd scans with
independently factored prime-only packing, checks global
maximality, witnesses and exact weights, smallest discrepancy,
prefix CRT sanity, and shifted-wheel forced offsets. It does
not enumerate the astronomical N_j in Section 4. The analytic
existence proof is separate from the finite checker.

Replay: bash research/maximal-chronology/check.sh

Residual: any proof must exploit genuine earlier-owner coverage
on bounded forward histories, not merely actual divisibility,
global maximality, or local prime-product capacity.
