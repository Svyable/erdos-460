# Reverse bridge: polynomial-scale primes cannot carry the required mass

Parent 6901f248280b331967802140ec781d6d8135c107.
Conditional on the written distinct-prime lower bound in PR43
72e67ff67ed28a400afadac8103fb898c4b7a89d.

Let n=P(Y), and suppose M(Y)<=C along an unbounded sequence.
Fix 0<epsilon<1. Mertens gives
sum_{n^epsilon<p<=sqrt(n)} 1/p=O_epsilon(1).
More strongly, for any fixed 0<delta<1, the entire range
exp(Y^delta)<p<=sqrt(n) has reciprocal mass
(1-delta) log Y+O(1).
Thus if PR43 supplies c log Y, choose delta>1-c/2
(and delta>0). At least (c/2) log Y must come from
Y<p<=exp(Y^delta). The qualifying use bound
d<=p^((log_2 log_2 p)^4) then puts every such owner and use
below exp(O(Y^delta (log Y)^4)), a subpolynomial scale in n.

A stronger variable cutoff is possible: for any f(Y)->infinity
with log f(Y)=o(log Y), primes above exp(Y/f(Y)) contribute
only log f(Y)+O(1)=o(log Y). Hence all but o(log Y) of the
required mass lies below that cutoff. To localize uses too,
take f(Y)=exp(sqrt(log Y)); then d<=exp(O(Y (log Y)^4/f(Y))).

This is a reverse necessary condition, not a contradiction.
The missing arithmetic is a bound on the distinct qualifying
prime mass of actual accepted translates in that short prefix,
under bounded reciprocal owner weight. Height alone cannot
give it, as the parent countermodel demonstrates.

The fixed-delta claim uses the same unknown absolute c as PR43.
No independent proof of that analytic input is claimed.

## Build back: causal predecessor certificate

For an actual owner a of prime p, every earlier positive offset
b=a-jp (j>=1) is rejected: acceptance would have acquired p earlier.
For any rejection witness q with owner c<b, q cannot equal p
by pairwise coprimality of accepted translates. Also q divides b-c.
This includes c=0. If gcd(n,b)=1 then c cannot be zero.
Consequently for a>Kp, the first K positive offsets congruent to
n modulo p are all rejected (take least positive residue r, offsets
r+jp for 0<=j<K). Either all are anchor-blocked, or there is a
positive earlier owner of a different prime. This is a necessary
causal certificate, not an independence assumption.

Split the delayed prime mass into A_K (all first K positions
anchor-blocked) and E_K (at least one anchor-eligible position).
For E_K choose the earliest eligible position b and any actual
witness q, c<b. Then p divides n-b, q divides n-b, q!=p,
q divides b-c, and c<a. The first K positions are within Kp.
Thus the delayed ledger reduces to anchor-only obstructions and
a directed two-prime incidence ledger at earlier offsets.
To close this route it suffices to prove A_K+E_K=o(log Y)
for some K tending to infinity with K^2=o(log Y), and the
separate multiplicity estimate from the parent. No such bound
is asserted here. The anchor-only class cannot be discarded
on arbitrary primorial multiples (previous CRT obstruction).
For exact primorials it is a question about actual residues
P(Y) mod p, not freely chosen CRT residues.

Causal.lean checks the divisibility and distinctness core for
arbitrary natural divisors p,q with p>=2, conditional on the
actual pairwise coprimality hypothesis. No prime distribution
or greedy existence theorem is certified by this file.
