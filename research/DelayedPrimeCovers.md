# Delayed-prime acquisition: quotient-sieve covering constraints

2026-12-06. Written reduction, not a proof of all-input full divergence.
Builds on PointwiseHeightBudget.md. The new lower-bound sieve is applied
to the quotient progression, not to the original relaxed-rough offsets.
This is a constraint on the causal dependency graph.

## 1. Each delayed prime requires a large prerequisite cover

Let p be a prime dividing a selected translate n-a (a>0).
For 1<=k<=L=floor((a-1)/p), the earlier offset d=a-kp is
positive and its translate equals p(v+k), where v=(n-a)/p>=1.

Every such offset is rejected and is blocked by an earlier acquired
prime q!=p. If v+k is z-rough then q>z, since q divides p(v+k)
and is distinct from p. Moreover q is acquired strictly before d,
hence strictly before a.

Let C be any set of k in [1,L] for which v+k is z-rough.
Let B consist of the primes q>z, q!=p acquired before a
(including the initial zero if applicable). For each k in C at least
one q in B satisfies k=-v mod q. Therefore the exact finite capacity
inequality is

    |C| <= sum_{q in B} (floor((L-1)/q)+1)
         <= |B| (L/z+1).

This is just a residue-class covering bound; it is not an independence
assumption. It applies to arbitrary subsets C and can be strengthened
by retaining the actual earlier-owner constraints.

Fix 0<eta<1/2 and z=floor(L^eta). The classical lower-bound linear
sieve on the consecutive interval v+1,...,v+L gives
|C| >= c_eta L/log L for all sufficiently large L, uniformly in v.
Consequently

    |B| >= c'_eta L^eta/log L.

So a prime delayed by L periods requires a growing number of
distinct large prerequisite primes. More informative than cardinality
alone is the exact reciprocal-plus-cardinality inequality

    sum_{q in B} 1/q + |B|/L >= c_eta/log L.

Neither inequality implies a large greedy weight: a selected
translate can own several primes, and late owners are cheap.

## 2. Simultaneous delayed-prime cover: share-aware upper bound

Fix A<n, a prime interval [P,2P] with 2P<=A/4, and let U
be any set of primes in that interval not acquired before A
but eventually acquired (not owned by initial zero).
Use the window A/2<=d<A (integer endpoints). For each p in U
there are H_p=A/(2p)+O(1) p-hits. Their cofactors (n-d)/p
are consecutive positive integers. With H=min H_p and
z=floor(H^eta), the same uniform lower sieve gives at least
c_eta H/log H rough-cofactor hits per p when H is large.

Each hit (p,d) is rejected by a previously acquired q!=p,
q>z. Let B be the earlier acquired primes q>z. Count the
incidences (p,d), assigning one blocker to each incidence.
For a fixed q in B, the number of incidences it can cover
is at most BOTH

    sum_{p in U, p!=q} (A/(pq)+1)
    (A/q+1) log n / log P.

For the first bound, p and q are distinct primes, so the
offsets occupy one residue class modulo pq. For the second,
there are at most A/q+1 offsets in the window divisible by q,
and each positive translate n-d<n has at most log n/log P
distinct prime divisors >=P. In fact U and B are disjoint.
This proves the necessary inequality

    c_eta |U| H/log H
      <= sum_{q in B} min(
          (A/q) sum_{p in U} 1/p + |U|,
          (A/q+1) log n/log P).

One may replace either upper bound by a smaller exact
intersection count. The estimate explicitly limits reuse of
one blocking prime across many delayed primes. It does NOT
show that the right side is too small; controlling the
acquisition-weight cost across many windows remains open.

## 3. Obstruction: even a fixed prime can be delayed arbitrarily

This rules out a seemingly plausible shortcut to the conjecture.

Fix a prime p>=5, D>=p, and M=product of all primes q<=D,
q!=p. Choose 1<=k<p with kM=2 mod p, and n=1+kM.
For sufficiently large D, n>D (alternatively add a multiple
of pM). Then n=3 mod p and n=1 mod q for every other q<=D.

Offset 1 is always selected. Any selected positive offset
2<=d<=D must have d-1 with no prime factor other than p:
otherwise that prime divides both n-d and n-1. Thus d-1
is a power of p (including p^0=1), and d is either 2 or
1 mod p. None of these offsets, nor offset 1 or the optional
initial offset, uses p, since n=3 mod p.

Yet p<n, and the verified prime-used theorem implies eventual
acquisition of p at some positive offset a>D.
Thus there is NO universal bound on a(p) depending on p alone,
even for a fixed prime and either convention. In this explicit
construction, log n = (1+o(1)) D by the prime number theorem
for the Chebyshev function (p fixed). So logarithmic-height
delays are real; an argument must exploit more than the
causal direction or local residue constraints.

The same example also satisfies the prerequisite-cover
inequality: all earlier p-hits have d-1>1 coprime to p, hence
are blocked by a prime factor of n-1. The height of n-1 pays
for many such primes at offset one. This is exactly the
phenomenon eliminated above polylogarithmic cutoff in the
height-budget argument, not a contradiction to it.

## 4. Next exact bottleneck

Use the simultaneous inequality above together with the earlier
height-budget estimate, and with a genuine estimate for the
total mass of primes acquired in comparable or delayed windows.
A proof that these share-aware prerequisite covers cannot persist
at all scales above polylog(n) along a bounded-W sequence would
advance the all-input problem. No such bound is established here.

Formal targets: delayed_cofactor_blocker, same_prime_hit_spacing,
residue_fiber_card_le and residue_cover_capacity in Pointwise.lean.
The last is a generic finite covering inequality, independent of
primality. The quotient-sieve and simultaneous incidence inequality
are written only. The earlier prime_log_budget cast error has a
patch; check exact-head CI before asserting any new certification.

Prior art: https://www.erdosproblems.com/460 (truncated subsidiary
questions); https://arxiv.org/abs/2606.17955 (Li, mean order and
pointwise upper estimates); https://erdos460paper.lovable.app/
(earlier discussion of the lower-sieve barrier); standard
lower-bound linear sieve as cited in PointwiseHeightBudget.md.
No novelty, solved status, or registry claim.
