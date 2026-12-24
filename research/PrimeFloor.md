# A disjoint prime-window floor for Erdős 460

**Written unconditional corollary of published short-interval prime estimates; Lean finite transfer only.** No priority claim, no resolution of (i) or (iii).

In the existing translated-coordinate notation,
R(n) = weight(n, roughSet(n)) = sum 1/d over 1 <= d < n with least prime factor of n-d greater than d (the unit is included).
The existing #320 floor retains offset 1, so R(n) >= 1. All prime values m=n-d with m>d are rough; distant prime-value bands are disjoint from the anchor at offset 1.

## Published inputs

* Guth–Maynard, [New large value estimates for Dirichlet polynomials, Corollary 1.3](https://arxiv.org/html/2405.20552v2): for every fixed exponent strictly above 17/30, uniform PNT in short intervals up to x^0.99.
* Baker–Harman–Pintz, [The difference between consecutive primes II, p. 562](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf#page=31): for every sufficiently large x, pi(x+x^(21/40))-pi(x) >= (9/100) x^(21/40)/log x. The inequality and coefficient are explicitly in the final displayed estimate, not an interpretation of the existence-only headline.
* Prior prime-distance floor observation [L296](https://erdosproblems.ai/wiki/theory/number_theory/L296_reciprocal_prime_distance_sum_half) only gives a prime-window contribution; its 1/2 bound depends on RH, and the same page notes the 13/30 unconditional consequence of Guth–Maynard. The new packaging below adds disjoint anchors and the BHP intermediate band. Historical priority unconfirmed.

## Written argument

Take small fixed eta>0 and fixed r>1, with a=21/40+eta, b=17/30+eta, c=1-eta and a<b<c. In the lower band of distances [n^a,n^b) form disjoint complete shells [D,rD), starting at n^a, discarding any incomplete last shell. Their translated values are all ~n, all greater than n/2, and all have offset at least 2. In each such shell the BHP estimate extends uniformly to length (r-1)D by subdividing into consecutive intervals of length x^(21/40) (with the left endpoint x of each subinterval) and discarding an incomplete last piece. Its relative length is o(1) uniformly since D >= n^(21/40+eta), and log x/log n -> 1 uniformly. Hence each shell contains at least (9/100-o(1))(r-1)D/log n primes.

In the upper band [n^b,n^c) do the same with Guth–Maynard and coefficient 1-o(1). Its short interval exponent can be taken 17/30+eta/2. If a shell exceeds the allowed upper interval length x^0.99, subdivide into intervals of length x^0.98 and discard an incomplete last piece; this is a uniformly negligible relative remainder for those shells. Integer rounding also costs o(D/log n). Each lower/upper shell therefore contributes at least (coefficient-o(1))(r-1)/(r log n), since every reciprocal is at least 1/(rD).

The number of complete shells in either logarithmic band [n^s,n^t) is (t-s)log n/log r+O(1), so the simultaneous prime mass has liminf at least
((r-1)/(r log r)) * ((9/100)(b-a)+(c-b)).
Let eta→0 and r↓1, then add the permanent offset 1:
```
liminf R(n) >= 1 + (9/100)(17/30-21/40) + (1-17/30)
             = 3449/2400 = 1.437083333...
```
Odd endpoints may retain offset 2 (+1/2), even endpoints with 3∤n offset 3 (+1/3); the remote windows are still disjoint. By the existing rough-forced lemma, this lower bound also holds for the full sum in both conventions. It says nothing about divergence.

## Exact Lean boundary

PrimeFloor.primeBand_subset, primeBand_disjoint, primeBand_weight_ge, primeBand_union, primeBand_add and shell_weights_eq prove the finite grid transfer using the actual existing Finite/ProblemSpec definitions. anchor_plus_shell_counts and anchor_plus_bands keep the disjoint local floor. floor_3449_of_supply is an exact implication with **explicit simultaneous lower mass supply** at every sufficiently late integer. The analytic proof above is written only, not a Lean implementation of either published deep prime theorem. No custom axioms, disguised assumptions or claim that the analytical bound itself is kernel-checked.

## Composite seam

The composite problem is not a prime-window count: any composite rough value m>1 has (n-m)^2<m. In the band n <= (n-m)^3, the exact cube theorem reduces roughness to a prime m>d or a product of two primes, both strictly greater than d. A P2 theorem without the minimum-factor restriction does not feed that condition: 35 = 5*7 fails at offset 5. The short prime intervals above do not give balanced-semiprime supply, and any fixed positive exponent band alone cannot give arbitrarily large reciprocal mass. The remaining issue is uniform same-endpoint supply across growing depths, not the new constant floor.


## Sharper four-band floor and residue rigidity (Dec 24 follow-up)

Two additional published inputs improve the same written argument, neither proved in Lean here:

- Shituo Lou and Qi Yao, [A Chebychev's type of prime number theorem in a short interval II](https://hrj.episciences.org/124) (1992): lower relative density 0.969 when the fixed interval exponent is strictly above 6/11.
- Shituo Lou and Qi Yao, [The number of primes in a short interval](https://hrj.episciences.org/127) (1993), Theorem 3, printed p. 25: lower relative density 0.99 for 11/20 < exponent ≤ 7/12.

Apply the same disjoint shell argument with arbitrarily small fixed margins above the lower endpoints in the four consecutive logarithmic distance bands. Subdivide into admissible intervals if necessary. The first three coefficients are 0.09, 0.969 and 0.99; Guth–Maynard gives 1 in the last band. All shell primes are in (n/2,n), and their distances tend to infinity uniformly, so any fixed lower cutoff B is allowed. Sending the margins to zero and the shell ratio to 1 gives:

```
c1 = (9/100)(6/11-21/40)
   + (969/1000)(11/20-6/11)
   + (99/100)(17/30-11/20) = 1251/55000
c2 = 1-17/30 = 13/30
liminf R(n) ≥ 1+c1+c2 = 240253/165000 = 1.456078787878...
```

The lower band can be regarded as a single interval covering all three subbands; any gaps have nonnegative mass. The upper band is adjacent. This establishes the written analytic premise RemoteSupply(c1,c2), for any requested fixed cutoff and error, when the cited analytic estimates are used. The Lean specialization floor_240253_of_supply proves the exact implication and rational normalization, not those analytic estimates.

**Rigidity:** if q is a fixed prime not dividing n and n>q, choose the smallest prime p not dividing n. Then p≤q, and n-p is rough: every smaller prime divides n but not n-p, and p itself does not divide n-p. Its contribution is at least 1/q; it is disjoint from offset 1 and every remote band starting above q. Thus, for any e>0, sufficiently late endpoints missing q have R(n)≥1+c1+c2+1/q-e. In particular an endpoint sufficiently near the floor by <1/(2q) must be divisible by q. Any sequence tending to infinity and asymptotically attaining this floor is eventually divisible by every prime in every fixed finite set. This is a necessary sharpness condition, not a proof that such a sequence exists or that this floor is the actual liminf. For these sequences every fixed offset d>1 eventually fails roughness (a prime factor of d divides n and thus n-d). The growing-depth supply question remains open.

The generic RemoteSupply interface, missing_prime_plus_bands, floor_of_remote_supply, eventual_prime_divides_of_near_floor, near_floor_sequence_prime_zero and near_floor_sequence_all_fixed_primes formalize the disjoint accounting and conditional rigidity; near_floor_240253_all_fixed_primes specializes the exact new constant. No new priority claim.


## Sharpness forces a growing short-offset drought

The shell argument above actually yields CutoffSupply(K,c1,c2) for K(n)=floor(sqrt(n)): the lower prime band starts at n^(21/40+eta), strictly beyond K, and the two remote bands are simultaneous. (It also works for K(n)=floor(n^(21/40)).) In the finite Lean transfer, shortRough(n,K) includes all rough translates with offsets 2 through K inclusive. The permanent anchor at 1, shortRough, and both remote bands are pairwise disjoint. Consequently:
- Along any sequence approaching 1+c1+c2 from above, the total shortRough mass tends to zero, not merely every fixed summand. This is near_floor_short_mass_zero.
- Every composite rough translate has offset less than sqrt(n), by composite_offset_sq. Hence after excluding the permanent offset 1, all composite rough mass tends to zero along any sharpness sequence. This is near_floor_composite_mass_zero.
- Conversely, a uniform lower bound delta on the short-offset mass adds delta to the lower floor, via floor_add_short_supply. This is the exact next analytic interface: any positive all-endpoint lower mass in the short range improves the floor; even a positive lower mass restricted to all hypothetical near-floor sequences rules out sharpness. No such positive short-range lower bound is proved in this packet.

The entire vanishing/composition argument is Lean-proved under the explicit CutoffSupply premise; verification of published prime-count inputs remains written, and neither sharpness nor (i)/(iii) is claimed.


## Reverse jaw: fixed-wheel upper mean and exact short/long decomposition

Let 0<α<1 and Pα(n)=Σ_{n^α<d<n/2, n−d prime}1/d. For any fixed integer Q≥1, the mean of Pα(n) over X<n≤2X with Q∣n tends to 1−α. Here is a written proof using only macroscopic PNT in arithmetic progressions; the complete asymptotic argument is NOT yet mechanized.

Fix η>0 with α<1−η. Sandwich the central offset range from below by [(2X)^α,X^(1−η)] and from above by [X^α,X^(1−η)], omitting or rounding boundary points as appropriate. The choice of inclusion at the endpoints costs a vanishing amount. Swap endpoints and offsets. For each central offset d, the admissible prime values are in (X−d,2X−d] in the residue −d mod Q. If gcd(d,Q)>1 none is possible once X is large (the prime would divide Q). For coprime d, uniformly in the central range, their number is (1+o(1))X/(φ(Q)log X), since these shifted intervals lie between (X,2X−X^(1−η)] and (X−X^(1−η),2X], and there are only finitely many residue classes. This follows by fixed-modulus PNT-AP and macroscopic squeezing. The harmonic sum of coprime offsets over the central range is (φ(Q)/Q)(1−η−α)log X+O_Q(1), by periodic residue counting. The factor φ(Q) cancels, and the population size is X/Q+O(1). Thus the normalized central contribution tends to 1−η−α. For the remaining offsets X^(1−η)<d≤X, bound each prime count by π(2X;Q,−d) in the coprime case, and zero in the noncoprime case (the admissible prime is >n/2>Q). This gives normalized tail at most 2η+o(1). Send η down to zero.

Consequently at α=13/25, in every fixed factorial wheel there are arbitrarily large endpoints with Pα≤12/25+ε for any ε>0. Diagonalize Q=k!, ε=1/(k+1), endpoint at least k+1 (or k+2) and sufficiently far out. Every fixed offset d>1 is eventually nonrough: a prime dividing d divides k! and n, and hence n−d. On the resulting actual endpoint sequence, anchor + long prime mass has limsup at most 37/25. The published-input lower floor above applies to that same long prime sum because all four prime bands start above n^(.525). Thus its liminf over all endpoints, and its best liminf over sequences eventually divisible by every fixed prime, both lie within [240253/165000,37/25]. This is a bracket for anchor + long prime mass ONLY, not for the full rough liminf. The remaining short mass is not controlled by the diagonal argument.

The actual Mathlib PNT-AP statement (at this project's locked pin fc4f59e577feb1a4956671bc04ac18aaaf8cd842, Mathlib/NumberTheory/LSeries/WeakPNT.lean) is consumed by pntAP_uniform_over_finite_residues. The finite prime-offset bijection and Fubini identities are primeBand_reindex, prime_weight_swap and remote_weight_swap; prime_offset_coprime_wheel removes the nonunit residue contribution; wheel_excludes_prefix and wheel_diagonal prove exact cutoff and selection. Still required: formalize the macroscopic interval squeeze, harmonic residue sum and tail normalization to certify the written asymptotic mean.

The exact finite whole-rough split, for n≥3, sqrt(n)≤K<n−1, is
R(n)=1+1/(n−1)+weight(shortRough(n,K))+weight(primeBand(n,K+1,n)).
The second term is the unit translate (not the permanent offset 1). All large-offset nonunit rough translates are prime by composite_offset_sq. exact_short_long_split formalizes this equality. In particular no extra overlap/error hypothesis is needed.

Finally the joint-selection theorem select_full_rough_from_drought couples a nonempty drought subset S with a remote-excess budget b over the entire population E. If remote mass is at least c on E, sum_E(remote−c)≤b, short mass≤s and unit cost≤u on S, there is an actual n∈S with
R(n)≤1+u+s+c+b/|S|.
The loss b/|S| cannot simply be replaced by b/|E|, because all remote excess could sit on S. This is a deterministic alternative to incorrectly assuming independence between short drought and long-prime mass. A positive fraction of drought endpoints in arbitrarily late fixed wheels would therefore be a sufficient route to a full upper bound, but that premise is not established.

The optional stronger preprint-input lower floor 12044357/8250000 ≈ 1.4599220606 follows by integrating Runbo Li's arXiv:2308.04458v8 Theorem 2/Table 1 lower coefficients .004,.075,.134,.169,.209,.249 at exponents .520–.525 with the already used Lou–Yao and Guth–Maynard bands. It is a written corollary of an unrefereed preprint, not promoted to the main published-input bound or claimed independently certified.
