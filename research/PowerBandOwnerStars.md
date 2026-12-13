# Power-band late-owner accounting and an unbounded actual owner star

There is a clean cross-band lemma, but its strongest natural local premise
is false. Neither result settles Erdős #460 or falsifies an absolute
upper bound on aggregate positive shortfall.

## Exact finite bridge

For integer K≥1 put X_j=2^(K^j), and let power band j be
[X_j,X_(j+1)). A witness is **late** when b<d≤b^K. An owner b
cannot occur in two nonneighboring power bands: if it occurs in i, then
b<X_(i+1), so b^K<X_(i+2). Thus per-band allocations with per-owner
capacity C/b combine at capacity 2C/b. Selected rows spend separately,
so the sum of candidate mass is bounded by (1+2C) times the owner weight
whenever the local allocation premises hold. This is not a claim that
contiguous sets suffice for the dyadic Hall problem. A concrete actual
two-band witness at n=137566, b=17 uses d=64715 and 66293, with owner
prime 263 and translates 263·277 and 263·271.

The Lean file also certifies the exact anchored-greedy implication
`unique_blocker_star`: once the earlier appearances of a prime are
anchor-blocked, b is its first compatible occurrence if all other factors
of n−b exceed b. Any later row with that prime and all other prime
factors larger than its offset has b as its only earlier blocker.

## Written theorem: no uniform per-band multiplier, even past log² n

For arbitrarily large integers M there is an anchored greedy endpoint n,
one selected owner b, and at least M distinct rejected offsets d, all
in a **single quartic power band**, such that:

* d exceeds (log n)², b<d≤b⁴ and P⁻(n−d)>sqrt(d);
* every d has exactly one earlier compatible owner, namely b, and the
  anchor does not block it;
* b·Σ_d 1/d≥M/6.

In fact d/(log n)^A→∞ for every fixed A>0 along this construction.
Thus a uniform allocation of all eligible rejected reciprocal mass
at capacity C/b fails even inside one power band. The star weight itself
is tiny, so this does not refute a capped or aggregate shortfall bound.

### Endpoint and early acquisition

Let K grow (take K=j for the j-th quartic power band). Let
X_j=2^(4^j), and choose a prime p in (X_j²,2X_j²) by Bertrand.
Take a prime ℓ₀ in (5K,10K), and Q=ℓ₀∏_(ℓ≤K+1)ℓ over primes ℓ.
The elementary bound Q≤(10K)^(K+2) gives Q=o(p).
Choose b in [Kp,(K+1)p) with b≡p mod each prime ℓ≤K+1 and
b≡2p mod ℓ₀. Such a residue exists by CRT and has many representatives
in the interval; exclude its sole possible multiple of p.

Choose q≡−1 mod ℓ≤K+1, q≡−2 mod ℓ₀, and set n=b+pq. Then Q|n and p∤n.
All earlier positive p-divisible offsets equal b−kp with 1≤k≤K.
Their translates are p(q+k). At k=1, q+1 is divisible by 2;
at k=2, q+2 is divisible by ℓ₀; at 3≤k≤K, q+k has a factor
of k−1, since q≡−1 mod each prime up to K+1. Hence the anchor
blocks each earlier occurrence of p.

Choose a set I of m→∞ distinct k for which k+1 is prime in (K+1,4K],
with m≤K/3; this is possible by the prime number theorem (or standard
Chebyshev bounds over the factor-four interval). Set D=(5K+1)p.
We will find q>D+4K such that q and q−k (k∈I) have no prime factor ≤D.
Then the only prime ≤b dividing n−b is p, and b is selected: any
common prime factor with an earlier translate divides the gap and
is at most b; p has no earlier selected occurrence. For d=b+kp,
the same argument gives p as unique possible blocking prime, so b is
the unique blocking owner. No prime dividing n blocks a row, since p∤n.
We have b<d<D≤b⁴ and p²>D eventually, so the rows are sqrt(d)-rough.
All d∈(X_j², (5K+1)2X_j²)⊆[X_j,X_(j+1)) for large j.
Finally there are m rows and b/d≥K/(5K+1)≥1/6.

### Elementary simultaneous roughness, with controlled endpoint height

For the forms q and q−k, the imposed residues already avoid all primes
of Q: for ℓ≤K+1, −1 and −1−k are nonzero (k+1 is prime >K+1);
for ℓ₀, −2 and −2−k are nonzero since k+2<ℓ₀.

Write q=q₀+Qu on its prescribed residue class. For each other prime
r≤D there are ρ_r≤m+1 forbidden residues for u; put η_r=ρ_r/r≤1/2
for large K. The sum of η_r is at most L=(m+1)(1+log D), by the
ordinary harmonic upper bound. The product ∏(1−η_r) is ≥e^(−2L).
Choose an odd R in [32L,32L+2]. The independent, odd Bonferroni
main term differs from the product by at most the next elementary
symmetric sum L^(R+1)/(R+1)!≤(e/32)^(R+1)≤e^(−2L)/2.

On an integer interval of length U, a subset S of primes contributes
U∏_(r∈S)η_r plus error at most ∏_(r∈S)ρ_r by CRT. The sum of
absolute errors over |S|≤R is at most (R+1)(D(m+1))^R.
Taking U=ceil(4 e^(2L)(R+1)(D(m+1))^R) therefore gives positive
actual survivor count. Start the interval immediately after q>D+4K.
This yields log q=O(K(log D)^2+K log K), hence the same bound on
log n. Since p>X_j² and K=j, every chosen d≫(log n)^A for any fixed A.
This construction uses no simultaneous prime-value hypothesis. Choosing
m comparable to K/log K and retaining the heaviest of at most three dyadic
shells gives reciprocal mass bounded below by a constant times 1/(p log K)
in a single shell with X/p comparable to K. The per-prime reciprocal
Selberg capacity in that regime is sharp up to constants; a uniformly
vanishing improvement of that single-prime bound cannot close the problem.

### What would actually flip #460?

The isolated star has weight O(m/(Kp)); it does not force large absolute
shortfall. One would need either enough same-endpoint stars to force
unbounded absolute shortfall or a way to charge their load at macroscopic
scale. A naive many-star CRT with primes near P and endpoint at least
the product of those primes cannot do this: for Z stars, the post-log²
condition at d≈KP and Z log P≤log n force Z/P≪sqrt(K/P)/log P.
No claim is made about small CRT residues resisting that restriction.

The collision geometry, budget composition and finite greedy-star adapter
are Lean declarations. The asymptotic existence construction is written
only. The finite Node replay uses prime cofactors as witnesses, not as an
assumption of the written theorem. The K=8 example has exact local
multiplier 32811374142999403605300/21400841950549891696669 > 1.5.

## Replay

```sh
lake build Finite
lake env lean -DwarningAsError=true research/PowerBandOwnerStars.lean
node research/check_power_band_owner_stars.js
```
