# Exact-zero inputs: deterministic reduction, no random sieve

2026-12-06. Written proof with a small exhaustive computational check.
The Lean interval implication and generic finite second-moment lemma are
candidates, not yet certified at this revision.

For either convention let A be the translated finite greedy set. If a prime
p<n does not divide the initial translate n when that translate is included,
then p divides some element of A. Indeed, if no element of A is divisible by
p, the translate p is coprime to all earlier selected translates and to the
optional initial translate. The greedy rule forces p into A.

If n/3<p<=(n-2)/2, the only possible positive multiples of p below n are p
and 2p, and p does not divide n. Both multiples are proper: p has divisor p
at most the offset n-p, and 2p has divisor 2 at most the offset n-2p. Thus
each prime in this interval forces some selected proper translate divisible
by p. Distinct such primes force distinct translates, since their product
exceeds n for n>9. It follows that

    P_b(n) >= [pi(floor((n-2)/2))-pi(floor(n/3))]/n.

By the prime number theorem the right side is asymptotic to 1/(6 log n).
The positivity conclusion needs only Nagura's classical prime-interval
theorem (1952): for every integer x>=25 there is a prime x<p<6x/5.
For n>=75 take x=ceil(n/3). Then x>=25 and
6x/5 <= (2/5)n + 4/5 < (n-2)/2. Such a prime satisfies the required
inequalities. See https://www.jstage.jst.go.jp/article/pjab1945/28/4/28_4_177/_article .

The remaining inputs 1<=n<75 were checked by direct integer greedy scanning
(see scripts/check_exact_zero.py). The exact-zero lists, conditional on the
classical interval theorem and the correctness of this small exhaustive
calculation, are:

    no zero initially: 1,2,3,5,7,11
    zero initially:    1,2,3,4,5,6,7,9,10,11,15,21

The lists concern positive n; n=0 is excluded. No claim is made that this
finite computation is a Lean proof. The executable scans actual gcds and
tests for any divisor between 2 and d inclusive; such a divisor exists
exactly when a prime divisor <=d exists.

This settles eventual strict positivity at the written-proof level, and
strengthens the exact-zero density consequence of NoAtomAtZero.md. It does
NOT replace the latter's more substantial uniform small-value density
statement: a positive sequence may still concentrate at zero. The generic
finite second-moment inequality in Finite.lean is a separate building block
for that argument. No novelty or registry claim.
