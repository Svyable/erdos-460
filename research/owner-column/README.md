# Killed route: uniform raw harmonic capacity of a middle owner

Base: 2dd20eeff17a6455433680dd3c74eb99b758ef57.
Read-only dependencies: PR43 live 72e67ff67ed28a400afadac8103fb898c4b7a89d
(original requested 4615315803303240d40ed0b18f5d8ad61520fbdc);
PR44 4f6aea1b7b177bd998f472df5226fff229e75773.
PR43 now has Middle.md and Middle.lean. Its simultaneous-prefix sieve
and prime-mass lower bound are written, not imported as certified.
PR44's antitone bracket is about a profinite model; not used here.

## Theorem (written CRT proof; finite collision core checked)

For every integer Y>=2 and every real C>0 there exist a multiple n
of P(Y) and an actual accepted middle offset a>Y, a^2<n, such that

    sum_{a<d, d^2<n, gcd(n,d)=1, gcd(n-a,n-d)>1} 1/d > C/a.

All d in this sum are rejected by the actual greedy process, although
they may have other earlier blockers as well. Thus even the raw column
capacity restricted to anchor-eligible demands has no uniform multiple
of its owner's weight, on primorial multiples. This does NOT assert
the same for exact primorials, a selected witness assignment, a
sieve-thinned demand family, or distinct reciprocal-prime mass.

Proof: take q the least prime >Y and p the next prime after q.
Let Q=P(Y)q, M=Qp. CRT gives 0<r<M with r=1 mod Q and r=q mod p.
Set d_k=r+kM for 1<=k<=K. Every prime factor of these offsets is
outside Qp. Choose n by CRT with n=0 mod P(Y), n=1 mod q,
n=q mod p, and n=1 mod every prime factor of the d_k. The moduli
are distinct primes, so choose a positive representative n>d_K^2.
The first accepted positive offsets are 1 and q: offsets 2..q-1
share a prime with the anchor; q is coprime to n and any prime
shared by n-q and n-1 would divide q-1, hence divide n, impossible.
Each d_k is coprime to n by construction. Both n-q and n-d_k are
divisible by p, so every d_k is rejected. Finally
sum_{k<=K}1/d_k >= (1/M) sum_{k<=K}1/(k+1), unbounded as K grows.
Take K sufficiently large to exceed C/q. This works for arbitrarily
large Y as well, with K depending on Y and C. No Dirichlet or PNT needed.

## Exact wall

For fixed Y, CRT can enlarge log n substantially; the construction
does not give bounded total middle weight. The shell bound O(1/log A)
sums to O(log log n) between Y and sqrt(n); discarding any fixed-power
tail leaves this order of upper bound. For n=P(Y), log n is comparable
to Y, so the same bound is O(log Y). Eligible offsets through Y^j
have at most j-1 prime factors counted with multiplicity (all >Y),
for j>=2; this alone supplies no acceptance bound.

The new PR43 written lower bound requires qualifying distinct witness
prime mass >= c log Y for every assignment. The unavoidable next
obligation for that lane is: find T(Y)>0 with T(Y)=o(log Y) and for
every sufficiently large Y an assignment of actual earlier prime
witnesses such that sum over middle owners a of
max(H_a - T(Y)/a,0)=o(log Y), uniformly as Y->infinity, where H_a
is the reciprocal mass of distinct qualifying primes defined in
PR43 Middle.md. This would imply primorial middle divergence, not
all-n divergence. Raw rejected harmonic mass is a different currency;
the theorem here kills only the unthinned per-column shortcut.
No claim that this obligation is necessary for every possible proof.

## Replay

python3 research/owner-column/replay.py
python3 -O research/owner-column/replay.py
lean -DwarningAsError=true research/owner-column/OwnerColumn.lean

The Python replay constructs actual CRT inputs, checks the accepted
prefix by gcd and verifies every displayed demand; exact Fraction
sums are used before decimal display. The Lean core checks the
collision implication, not CRT existence or harmonic divergence.
No external submission, merge or modification of existing PR branches.
