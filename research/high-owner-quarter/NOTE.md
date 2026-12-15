# Arbitrarily expensive high-owner quarter-rough fibres

Status: written unconditional theorem using the classical divergence of reciprocal
primes in every fixed reduced arithmetic progression. The finite mask-to-greedy
implication is Lean-checked against the exact PR #122 definitions. The prime
supply, CRT existence and reciprocal divergence are NOT formalized here.

**Claim.** For every Y >= 2, K > 0 and N, there exist n > N divisible by
the Y-primorial, a selected owner b > Y in the anchored strict scan, and
finitely many distinct primes p > b such that a = b + 2p is rejected,
quarter-rough, has a^3 < n and has (b,p) as its unique earlier blocking
owner/prime, and b times the sum of 1/a exceeds K.

**Proof.** Let b be the least prime greater than Y and P the product of primes
q < b. The CRT gives a reduced class modulo Pb with p = -b (mod P) and
p = -1 (mod b). Choose finitely many primes p > b from that class with
sum 1/p > 3K/b, by the divergence of reciprocal primes in a fixed reduced
arithmetic progression. Let M be the largest b+2p. By CRT choose n larger
than max(N,M^3) with residues 0 at every prime q < b, -1 at b, and b
at every prime b < q <= M. Thus n is even, P divides n, and b is the
first prime not dividing n.

The first missing prime b is selected: any common prime divisor r of
n-b and an earlier n-c would divide b-c, hence r <= b. For r < b,
r divides n, impossible since b is prime; r = b also contradicts the
chosen residue. This includes c=0. For a=b+2p, every prime q <= a
dividing n-a equals p: for q<b, n-a = b (mod q); for q=b,
n-a = 1 (mod b); for q>b, n-a = -2p (mod q). Since p>b>2,
a<4p. Hence a is quarter-rough. The prime p divides n-b and n-a,
so a is rejected, and any earlier blocking prime must be p (it divides
the difference of offsets). Pairwise coprimality of accepted n-c,
including n, makes b its unique earlier owner. Finally a<3p,
so b sum 1/a > (b/3) sum 1/p > K. All offsets are strictly between 0
and n and a>3b. This works for arbitrarily large Y and N.

**Hypothesis ledger.** Unlike the owner-1 obstruction in PR #129, b is
the first prime omitted from an arbitrarily long initial prime segment.
The selected high owner is genuine; distinct witness primes and unique
blockers are enforced. This disproves a universal constant owner-wise
reciprocal charge even after discarding bounded owners and restricting
to below the cubic cutoff. The construction is NOT an exact primorial
construction; extra prime factors of n are uncontrolled. It does not
bound the total selected weight on this sequence, disprove full
divergence, or rule out height-dependent tariffs or aggregate estimates.
The antecedent of the finite mask theorem is sufficient, not necessary
(e.g. the 19-primorial's owner 31 and targets 89,149). No priority claim.

Next gate: a same-endpoint global reciprocal inequality sensitive to
height and the supply of eligible predecessors, not a universal
per-owner tariff.
