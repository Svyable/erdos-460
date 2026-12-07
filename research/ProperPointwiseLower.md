# A stronger deterministic pointwise lower bound for the proper sum

Written proof candidate, 2026-12-06. Not yet kernel-certified. Builds
on the verified prime-reservation characterization. Only the final
asymptotic evaluation uses the prime number theorem.

For both initial conventions,

    liminf_{n->infinity} (log n) P_b(n) >= log 2.

This improves the earlier lower bound 1/(6 log n), and is consistent
with the written zero-liminf theorem. It does not assert the constant
log 2 is optimal.

## 1. A weight lower bound from nonreserved large primes

Let P be any set of nonreserved primes p<n with p^2>n.
Every p in P divides some selected proper translate m_p by the
reservation theorem. A translate m<n cannot be divisible by two
distinct primes p,q>sqrt(n): their product exceeds n and divides m.
Thus the map p -> m_p is injective. Also m_p>=p, so

    P_b(n) >= sum_{p in P} 1/(n-m_p)
            >= sum_{p in P} 1/(n-p).

This exact finite inequality does not require a distribution theorem.

## 2. Only boundedly many reservations in a macroscopic interval

Fix an integer K>=3. For n>K² consider the primes n/K < p <= n/2.
Every such p satisfies p²>n. A rough translate m<n divisible by p
must have offset d=n-m<p. Since n>=2p, m>p. Write m=jp, with
2<=j<K (the weak bound j<=K also suffices). Some prime q divides j,
so q divides m and q<=j<=K. Roughness forces d<q<=K. Hence every
reserved prime in the interval divides one of

    n, n-1, ..., n-(K-1).

The n entry covers optional initial offset zero, whether or not it
is actually included. Each positive integer in this list has at
most one prime factor exceeding sqrt(n), since two distinct factors
would have product >n. Therefore at most K primes in the interval
are reserved.

By section 1, all the other primes in the interval give distinct
proper translates. The removed weight is at most 2K/n, since p<=n/2.
We obtain the deterministic inequality, for n>K²,

    P_b(n) >= sum_{n/K < p <= n/2, p prime} 1/(n-p) - 2K/n.

## 3. Asymptotic consequence

For fixed K the prime number theorem and partial summation give

    (log n) sum_{n/K < p <= n/2} 1/(n-p)
      -> integral_{1/K}^{1/2} du/(1-u)
       = log(2(1-1/K)).

For completeness, the measures (log n)/n times the counting measure
of the normalized prime positions p/n converge weakly on this fixed
interval to ordinary Lebesgue measure, by the prime number theorem
at each fixed endpoint. The integrand 1/(1-u) is continuous and bounded
there. Equivalently, use upper and lower Riemann sums on a fixed
partition of the interval. The loss 2K log n/n tends to zero.
Take liminf in n first, then K->infinity, proving the claim.

## Formalization plan

Finite.lean adds candidates for uniqueness of the large prime
divisor, the small offset of a reserved large prime, and the general
weighted prime-to-translate injection. Remaining: count the reserved
primes using the finite list of near-endpoint integers, specialize
the exact inequality, and use an appropriate PNT statement only
for the asymptotic corollary. No claim that any new target passes
CI until the exact run succeeds. No novelty or registration claim.
