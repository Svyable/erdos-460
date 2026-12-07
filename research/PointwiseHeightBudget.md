# A direct attack on full pointwise divergence: height-localized collisions

2026-12-06. Written reductions and Lean candidates; NOT a proof of
the open all-input divergence problem. The target is the full positive
truncated sum W_b(n), in either initial convention, through offset n-1.
See https://www.erdosproblems.com/460 and
https://www.erdosproblems.com/forum/thread/460.
Prior work: Chojecki's self-rough reduction; Li's average-order and
pointwise upper estimates in https://arxiv.org/abs/2606.17955.

## 1. Uniformly divergent supply of relaxed-rough candidates

Fix 0<theta<1/2. Write p^-(1)=infinity, and call d relaxed-rough
if p^-(n-d)>d^theta. For a dyadic block x<=d<2x<n, the number of
integers m=n-d with p^-(m)>(2x)^theta is >=c_theta x/log x for
sufficiently large x, uniformly in n. This follows from the
classical lower-bound linear sieve for consecutive integers:
the interval has exact density 1/k with error <=1 for multiples
of k; take level x/(log x)^C and cutoff z=(2x)^theta.
The sieve parameter log(level)/log(z) tends to 1/theta>2.
Mertens' product estimate yields the bound. These candidates
are all relaxed-rough. See Kevin Ford's sieve lecture notes,
https://ford126.web.illinois.edu/sieve2023.pdf (linear sieve and
Jacobsthal sections). No lower bound is asserted at theta=1,
which is the original forced-rough difficulty.

Thus the relaxed harmonic supply T_theta(n) is uniformly
>=c'_theta log log n-O_theta(1). If we discard offsets
d<L=(log n)^A with fixed A>0, the same dyadic argument gives

    T_theta^{>=L}(n) >= c'_theta log log n
                            - O_theta,A(log log log n+1).

This estimate is a standard sieve consequence, not a new theorem
about the greedy algorithm.

## 2. Exact blocking witness and its reciprocal capacity

Let S be the selected positive offsets and I=S or S union {0}
depending on the initial convention. For every rejected positive
d there is a in I, a<d, and a prime p dividing both n-a and n-d.
In particular p|d-a. For relaxed-rough d, p>d^theta.

Fix (a,p). A rejected relaxed-rough offset it can block has
d=a+kp with integer k>=1 and d<p^(1/theta). Therefore the entire
possible reciprocal load of the pair, even ignoring the
additional roughness and selection conditions, is bounded by

    sum_{k>=1, a+kp<p^(1/theta)} 1/(a+kp)
      <= (1+log(p^(1/theta-1)))/p
      <= C_theta log(p)/p

using a>=0 and the harmonic integral bound. This bound does
not depend on n. It is legitimate to sum this capacity over
blockers: each rejected candidate has at least one witness;
overcounting yields an upper bound.

## 3. Arithmetic height removes early blockers

For any positive m, sum_{p|m} log p <= log m, because the
product of its distinct prime divisors divides m. In particular
the log budget of prime factors of each n-a is <=log n.

For Q>0, the total capacity of positive selected offsets a
using a prime p>aQ is at most

    C_theta sum_{a in S} sum_{p|n-a, p>aQ} log(p)/p
      <= C_theta (log n)/Q * W_b(n).

This is an all-input bound with NO probabilistic or distribution
assumption. For the initial offset 0, if d>=L then p>L^theta.
Its total possible capacity is <=C_theta log(n)/L^theta.

Choose Q=(log n)^2 and L=(log n)^A with A theta>1. The first
bound is O_theta(W_b(n)/log n), the second o(1). Hence along any
hypothetical bounded-full-weight counterexample sequence, all
but o(1) of the rejected relaxed mass above L must have a
positive witness satisfying

    d^theta < p <= a (log n)^2,     p | n-a,     p | d-a.

Let C_late(n) be the harmonic weight of rejected relaxed
candidates d>=L that have at least one such witness. The
explicit all-input inequality is

    (1+O_theta(1/log n)) W_b(n)+C_late(n)
        >= c'_theta log log n-O_theta,A(log log log n+1).

In particular, any bounded counterexample has divergent
late-collision mass. A uniform bound C_late=o(log log n)
along bounded-weight sequences would settle the full conjecture.

This is a substantive localization but NOT yet such a bound.
A naive bound by summing log(p)/p over all used primes can
be as large as O(log n), so it cannot close the argument.
The remaining region satisfies a^theta<p<=a(log n)^2; it
contains both first-hit primes p>a and delayed primes p<=a.

## 4. Delayed prime acquisition has a causal constraint

If p|n-a for a selected a, then every earlier positive d<a
with p|n-d was rejected, since selected translates are pairwise
coprime. Any earlier blocker (e,q) for such d must have q!=p:
p cannot already be used by a selected translate or included
initial offset, since that would prevent selection at a.

Thus if a is a late acquisition of p, the previous hits
a-p,a-2p,...>0 are covered by earlier, distinct primes.
This is a directed acyclic constraint (each step moves to a
strictly earlier offset), stronger than treating all forbidden
residue classes independently. The open target is to exploit
the combined reciprocal cost of these prerequisite blockers.

Possible next attacks:
* Bound the weighted number of delayed hits by their earlier
  causal cover, rather than charging p independently.
* Bound simultaneous comparable-scale prime factors of
  selected near-endpoint translates using short-interval
  multiplicative estimates, rather than the crude log budget.
* Use a constrained covering optimization to identify sharp
  deterministic inequalities and test them on actual integers.

## 5. A complementary local-mean reduction

Write R(n) for the forced rough sum and R_h(n+h) for its
prefix through offset h. If d>h is rough at n+h, then the
same translate m=n+h-d<n has old offset d-h, and is rough
at n. Its old reciprocal is larger. Consequently

    R(n+h) <= R(n)+R_h(n+h).

This gives a direct reduction from pointwise divergence to
a sufficiently strong uniform local mean or local maximum
theorem. For instance a uniform local lower bound
max_{0<=h<=H(n)} R(n+h) >= c log log n together with
a uniform prefix upper bound O(log log H(n)) would suffice
if log log H(n)=o(log log n). The usual upper-bound sieve
on dyadic blocks gives that prefix bound for arbitrary
integer inputs. Existing density-one estimates alone do
not give the required local lower bound. This route and
the collision route are distinct; neither is closed here.

## 6. Formalization and evidence

Pointwise.lean isolates eight finite targets: blocking witness,
gap bound, relaxed cutoff, causal constraint for delayed primes,
rough-tail translation, logarithmic prime-factor budget,
large-ratio prime budget, and generic finite charging.
The dyadic sieve lower bound, reciprocal capacity summation
and the final asymptotic combination remain written arguments.
No custom axioms, hidden admits, or claims of exact-head CI
success before the audit completes. No priority or registry claim.
