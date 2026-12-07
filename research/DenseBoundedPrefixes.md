# Dense bounded-prefix configurations: a compactness obstruction

Written proof candidate, 2026-12-06. The finite support and harmonic
comparison lemmas have Lean candidates. No claim of a counterexample
to the original integer full truncated divergence problem.

## 1. Deterministic support restriction

Let n>D>=2, fix Y>=2, and suppose every prime Y<p<=D divides n-1.
Offset 1 is forced in both conventions. If a selected offset d>1,
d<=D, has a prime p>Y dividing d-1, then p<=d-1<=D, hence p divides
n-1 and n-d. This contradicts pairwise coprimality with offset 1.
Thus d-1 is Y-smooth (including 1). Consequently

    W_D(n) <= 1 + sum_{t>=1, t Y-smooth} 1/t
           = 1 + product_{p<=Y}(1-1/p)^(-1) = C_Y.

Here W_D is the sum of selected positive reciprocal offsets through D.
The bound is independent of D and n. The infinite product equality is
just a finite product of geometric series, using unique factorization.
The tail of selected offsets d>T>=2 is at most

    (T-1)^(-delta) product_{p<=Y}(1-p^(-(1-delta)))^(-1)

for any 0<delta<1, by 1/t <= (T-1)^(-delta)/t^(1-delta).

## 2. Every finite residue cylinder contains bounded prefixes

Fix arbitrary residues modulo primes <=Y. For every D>=Y, CRT permits
these residues together with n=1 modulo each prime Y<p<=D. Choose
positive n>D in the resulting progression. The compatible prefix
functions are periodic, so the same construction gives a single point
X of the product of prime residue spaces, with X=1 at every p>Y.
The infinite greedy prefix is well defined via consistent finite
prefix rules; every prefix satisfies W_D(X)<=C_Y.

Thus the bounded-full-prefix set is dense in the product topology.
This conclusion also holds in the full profinite integer space:
for an arbitrary finite modulus cylinder, fix its prescribed prime
power residues, choose Y above all its prime factors, and choose
residue 1 modulo every prime above Y. No higher prime powers affect
the greedy membership predicates.

If the weighted rough-prefix argument in RoughPrefixDivergence.md
is established, the same bounded set has Haar measure zero, and its
complement is a dense G_delta set of full measure. Indeed each set
{X: W_D(X)>B} is clopen, and the union over D has full measure for
each B; the divergence set is their countable intersection. The
bounded set is therefore dense and meagre. No probability theorem
is necessary for the density of the bounded configurations themselves.

## 3. Implications and limitation

A sequence of integers with bounded full truncated weights would
have a subsequence converging in the product topology to a bounded
prefix configuration. But such configurations exist in every
cylinder, so a contradiction based solely on compactness and finite
congruence constraints cannot work. The crucial missing input is
a uniform relation between the integer height n and the moving
cutoff D. CRT here permits n>D, not n<=D+1. For fixed Y the product
of primes Y<p<=D grows exponentially in D; in general this method
does not control the part D<d<n.

This is stronger than the isolated minimum-prefix examples in
PrimeReservationAndLocalObstruction.md. It neither proves nor
disproves pointwise divergence of full truncated sums or rough sums.

## 4. Verification targets

Finite.lean isolates offset-one selection, the smooth support
restriction and comparison with a finite smooth reciprocal sum.
No analytic axioms are introduced. To formalize the infinite product
bound, use unique factorization and finite geometric products.
Prior art: problem and discussion https://www.erdosproblems.com/460
and https://www.erdosproblems.com/forum/thread/460 ; Li's self-rough
construction and CRT examples https://arxiv.org/abs/2606.17955 .
No independent novelty claim.
