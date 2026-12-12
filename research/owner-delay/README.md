# Arbitrarily delayed actual prime acquisition on primorial multiples

Written theorem, finite Lean acceptance core, exact CRT replay.
Parent b97874e9bd5f4f1429fa72c77d9820b838b2cf73.
Read-only dependency PR43 72e67ff67ed28a400afadac8103fb898c4b7a89d.

For every integer Y>=3 there exist n divisible by P(Y), a prime p>Y,
an actual accepted middle offset a and a rejected anchor-eligible
middle offset d>a such that p is first acquired at a, p divides
n-d, and a/p >= q-2 > Y-2, where q is the least prime above Y.
For sufficiently large Y the witness also satisfies PR43's
p/Y^2 <= a < d <= p^((log_2 log_2 p)^4).

Proof. Put P=P(Y), choose any prime p>P with p>q, and let
r be the least nonnegative residue of 2p modulo P. Since Y>=3,
0<r<P<p. Set a=r+(q-2)p and d=a+Pp.
The offsets b<a congruent to r mod p are precisely r+kp
for 0<=k<q-2. Modulo P these equal (k+2)p, so each has
a prime divisor <=Y. In contrast a and d are coprime to P
because both are congruent to qp mod P.

Prescribe n=0 mod P, n=r mod p. For each prime s>Y other than
p with s<=a, forbid residue a mod s; also forbid zero if s
divides a or d. For primes s>a dividing d forbid zero.
Each such prime is >=5, so these at most two forbidden residues
leave a choice. CRT gives n, and adding a multiple of its modulus
ensures n>d^2. Now gcd(n,a)=gcd(n,d)=1: small prime factors
are excluded by construction and a,d are not divisible by p
because r is nonzero. (For a, all factors are <=a.)
The only prime <=a dividing n-a is p. Any earlier positive
accepted mark sharing a prime with n-a must share a prime <=a
by the gap lemma, hence p. Its offset would be congruent to r
mod p and anchor-blocked, a contradiction. Thus a is accepted
and is the first p-owner. The anchor does not own p.
Since d-a=Pp, d is rejected and anchor-eligible.
The delay ratio a/p >= q-2 follows immediately.
Since P<p, q<p, r<p, d<2p^2; the qualifying upper cutoff
holds for sufficiently large p. The lower cutoff is immediate.

This kills any uniform pointwise acquisition-delay bound on
primorial multiples, even restricted to actual qualifying witnesses.
It does not kill a bound on aggregate distinct prime excess, or
a bound specific to exact primorials. In particular the CRT modulus
can be huge; no bounded full weight or divergent prime mass is claimed.

## Next obligation
The remaining PR43 lane needs a distributional or amortized statement
for exact primorials, not a universal bound on each a/p. Separate
owners with large a/p from those with many comparable primes.
Neither the raw capacity obstruction nor this delay obstruction
provides a lower bound on their total reciprocal-prime mass.
No transfer of proof status from multiples to exact primorials.

## Replay
python3 research/owner-delay/replay.py
python3 -O research/owner-delay/replay.py
lean -DwarningAsError=true research/owner-delay/Delay.lean

The core checks gap divisibility and the finite acceptance criterion.
CRT existence and asymptotic qualification are written only.
The replay independently scans actual accepted marks through a,
checks first ownership, and checks the later rejected witness.
No external submission or merge.
