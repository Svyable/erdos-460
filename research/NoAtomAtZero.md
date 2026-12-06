# No atom at zero: elementary second-moment reduction for Erdős 460

2026-12-06. Written proof candidate; not Lean-certified or independently
reviewed. Builds on the finite greedy rule and the limiting-law construction
in ProperLimitingLaw.md. No Mertens estimate, uniform sieve theorem, or Li
average-order theorem is needed.

## Target and stronger finite reduction

For either convention b, let V_D(X) be the finite proper sum through offset
D in the profinite residue model and V its increasing limit. Then

    Pr(V=0)=0.

In particular, conditional on the previously established written
weak-convergence theorem, the set of finite inputs n with P_b(n)=0
has natural density zero. This does NOT assert that there are no such
finite inputs, or that the limiting law has no atoms at positive values.

The proof gives the following directly finite bound. For a prime p,
a cutoff Y>=max(p,2), and D>Y, let M=product of primes <=Y.
Define R_b(p) to be the event that p is reserved by the initial
zero offset or by a rough selected offset <p (see below). With
H=floor(D/M) and H>=1, we have

    Pr(V_(2D)=0) <= Pr(R_b(p)) + exp(1/Y)-1
                    + sqrt(2D+1)/H.                 (1)

All events on the left and in the proof are finite congruence events;
probabilities can equivalently be defined by uniform residues modulo
the product of primes <=2D. In fact (1) also bounds
Pr(V_(2D)<1/(2D)), since a proper offset <=2D contributes at least 1/(2D).
The error can be made arbitrarily small by choosing p, then Y, then D.
The bound yields Pr(V=0)=0 without using a probabilistic limit exchange
or a density theorem for random primes.

## 1. The reserved-prime obstruction

For a fixed prime p, write r for X mod p in {0,...,p-1}. In the
zero-included convention, p is reserved if r=0 (initial offset zero),
or if 0<r<p and the translate X-r is rough at cutoff r.
In the no-zero convention only the latter option is allowed.
When r=0 the first positive offset divisible by p is p, which is proper,
not rough.

A rough positive offset e sharing a factor p must have e<p, and must
satisfy e=r mod p, so it can only be e=r. The rough-forced lemma from
Finite.lean makes the definition exact. All facts involve residues
modulo primes <=p.

If p is not reserved and there is an offset d>p such that

    p divides X-d, and no prime q<=d other than p divides X-d,

then V_d>=1/d. Indeed if any earlier proper offset was selected, its
reciprocal is >=1/d. Otherwise all earlier selected positive offsets
are rough. Any incompatibility with an earlier e<d would give a common
prime q dividing d-e, so q<=d and therefore q=p. But an earlier rough
offset using p or initial zero using p is excluded by nonreservation.
The greedy rule forces d, which is proper. This is purely a finite
residue argument and transfers to sufficiently large integer representatives
of the residues. It also shows that, almost surely, every prime not used
by the initial offset is eventually used by a selected positive offset:
if a previous selected offset already uses p we are done; if not, the
same witness is admissible.

## 2. A finite elementary random-sieve witness lemma

Fix p<=Y and condition on *any* residues of X modulo all primes <=Y.
Choose one residue class a mod M by CRT: a=X mod p and a!=X mod q
for every other prime q<=Y. Such a class always exists, including q=2,
since only one residue is forbidden for each q!=p.

In [D,2D) there are h>=floor(D/M)=H consecutive points of this
arithmetic progression (with spacing M). For each such d let I_d
be the indicator that d avoids the random residue X mod q for
every prime Y<q<=2D. The random residues at these primes are independent
and uniform even under the conditioning. Then

    alpha = E I_d = product_{Y<q<=2D}(1-1/q)
    Z = sum_d I_d
    E Z = h alpha.

Every survivor is a witness in section 1, since d>p and all primes
<=d other than p have been excluded. We use the cutoff 2D, not d,
to give all candidates identical first moments.

### First moment without Mertens

All primes q>Y>=2 are odd. Removing factors in (0,1) increases the
product, so

    alpha >= product_{odd 3<=j<=2D+1}(1-1/j)
          >= product_{k=1}^D sqrt((2k-1)/(2k+1))
           = 1/sqrt(2D+1).

Here (2k)^2 >= (2k-1)(2k+1). Thus E Z tends to infinity for fixed
Y as D tends to infinity, uniformly over all conditioned residues.
No prime-counting estimate is required.

### Pair correlations and divisor expansion

For distinct candidates d,e, a prime q>Y contributes to
E(I_d I_e)/alpha^2 a factor

    q/(q-1)                            if q divides d-e,
    (1-2/q)/(1-1/q)^2 <=1             otherwise.

Write |d-e|=M t where 1<=t<h. Since q>Y does not divide M,

    E(I_d I_e)/alpha^2
      <= F(t) = product_{q>Y, q divides t}(1+1/(q-1))
      = sum_{a | t, a squarefree, all q|a >Y} w(a),

where w(a)=product_{q|a}1/(q-1), including w(1)=1.

For each positive a, the number of ordered distinct pairs of indices
in {1,...,h} with a dividing their difference is
2 sum_{j=1}^{floor((h-1)/a)}(h-ja), at most h(h-1)/a.
To see this, group the decreasing weights h-t for t=1,...,h-1
into blocks of a consecutive t; each complete block has sum at
least a times its last weight. Therefore

    sum_{d!=e} F(|d-e|/M)
       <= h(h-1) sum_{a squarefree, all q|a>Y} w(a)/a
       = h(h-1) product_{q>Y}(1+1/(q(q-1)))
       <= h(h-1) exp(1/Y).

The infinite product is just an upper bound for a finite divisor
expansion: one can restrict all q<=h, then use log(1+x)<=x and the
telescoping sum sum_{j>Y}1/(j(j-1))=1/Y.

It follows that

    E Z^2 <= h alpha + alpha^2 h(h-1) exp(1/Y)
    Var(Z)/(E Z)^2 <= 1/(h alpha) + exp(1/Y)-1.

By Chebyshev,

    Pr(Z=0 | residues through Y)
       <= sqrt(2D+1)/H + exp(1/Y)-1.

The bound is uniform over all choices of the conditioned residues;
it holds for the unconditional probability as well. In particular
for every fixed p and any K, the probability that there is NO witness
d>K is at most exp(1/Y)-1 for every Y>=p, by taking D>K arbitrarily
large. Let Y tend to infinity. A countable intersection over p and K
shows that almost surely every prime has arbitrarily large witnesses.
This last almost-sure statement is optional for (1).

## 3. Reservation probability tends to zero

Let B>=2 be fixed and p>B. If the residue r=X mod p is <B,
its probability is B/p. Otherwise a reservation requires roughness
at cutoff r>=B; for each prime q<=B the translate X-r must avoid
divisibility by q. By independence of residues, conditional on r,

    Pr(R_b(p)) <= B/p + product_{q<=B}(1-1/q)
               <= B/p + 1/H_B,

where H_B=sum_{1<=j<=B}1/j. The last bound is the elementary finite
Euler product inequality: all integers <=B have prime factors <=B,
so expanding the finite geometric prime product majorizes H_B.
The term B/p includes the possible reservation at zero in the
zero-included convention. Taking p to infinity and then B to infinity
proves Pr(R_b(p)) -> 0 along primes.

## 4. Conclusion and formalization strategy

Combine sections 1-3. The event V_(2D)<1/(2D) is contained in
R_b(p) union {Z=0}, proving (1). For V=0 it suffices to first take
D to infinity at fixed p,Y; then Y to infinity at fixed p; finally
p to infinity. Thus Pr(V=0)=0. No uniformity in p or Y is needed.
By continuity of probability from above, Pr(V<=epsilon) tends to zero
as epsilon decreases to zero. The earlier zero-liminf argument still
shows Pr(V<=epsilon)>0 for each epsilon>0. If the empirical weak
convergence is verified, the closed-set Portmanteau inequality for {0}
gives upper natural density of exact-zero inputs at most Pr(V=0)=0.

One can alternatively avoid constructing a measure altogether for the
finite-input consequence: for each p,Y,D the periodic prefix
through 2D gives the same bound on upper density of inputs with
P_b(n)<1/(2D) (ignore n<=2D). Choosing parameters in the indicated
order makes that upper density arbitrarily small. Hence

    lim_{epsilon downarrow 0} limsup_{N->infinity}
      (1/N) #{n<=N : P_b(n)<epsilon} = 0,

directly from finite CRT, with no reliance on the uniform L1 tail proof.
This is a good Mathlib-only formalization target because no asymptotic
probability construction is required.

Formal building blocks: (i) deterministic nonreserved witness forces
a proper offset; (ii) finite CRT cylinder counting; (iii) first and
second factorial moments of a finite set of surviving offsets;
(iv) weighted divisor expansion and the telescoping product bound;
(v) epsilon parameter selection and periodic density. No custom axioms.

## Related prior art and scope

Banks, Ford and Tao, *Large prime gaps and probabilistic models*,
Inventiones Mathematicae 233 (2023), DOI
https://doi.org/10.1007/s00222-023-01199-0
(preprint https://arxiv.org/abs/1908.08613), develop the random
residue-class sieve model. Its pairwise congruence structure is the
relevant antecedent; the proof above uses only a finite second-moment
upper bound, not their deep prime-gap theorems. No independent priority
for random sieve moments is claimed.

Erdős 460 discussion https://www.erdosproblems.com/forum/thread/460
and earlier repository notes describe the rough/proper distinction.
The exact atom result has not been established as novel by this search.
The full truncated divergence and rough-only pointwise questions remain
open in this work. This is a written candidate, not a registered proof.
