# Reflected prime blockers for Erdős 460(iii)

Fix D ≥ 2. Let S be the nonempty set of primes in (D,2D], with least
element l. Call an endpoint n clean if n > 2D, every prime through D
divides n and no prime in S divides n. Put

    B(n) = sum of 1/p over p in S with Rough(n-p,p).

Here Rough uses the repository's Finite.lean definition, so a divisor
equal to the cutoff counts as a blocker. Every summand is forced in
both greedy conventions.

For clean n and m such that every q in S divides n+m, we have

    B(n) + B(m) ≥ sum of 1/p over p in S + 1/l.

Every clean n has such partners beyond any prescribed threshold K.
Take m = (2D)! (n+K+2D+1) − n.

## Why the mirror works

For every failed prime p, charge its least blocking prime q. Small
primes divide the endpoint and cannot divide p. The case q=p would
force p to divide the endpoint. Thus D < q < p ≤ 2D.

On one side distinct failures are too close to share q. On opposite
sides a shared blocker would divide p+r, since q divides n+m.
But 2q < p+r < 4q, so p+r = 3q, impossible by parity. Each blocker
therefore pays at most once across both endpoints.

Charge the lost reciprocal to the next prime after q in S. This prime
is at most p, so its reciprocal pays the full loss. Distinct blockers
have distinct successors. The first prime cannot be charged. Subtract
the resulting budget from two copies of the band to get the inequality.

## Sharp example and limitation

Take D = 10, n = 90510, m = 9609180. The sum of the endpoints is
9699690, the product of primes through 19. At n the blockers 11, 13,
17 kill 13, 17, 19 respectively. At m all four primes survive. Equality
holds and n retains only 11. Run `python3 research/check_reflected_band.py`
for exact controls, separate from the general Lean proof.

The result controls a pair on one band. The endpoint with more surviving
mass can depend on the band. Neither a lower bound of half the band at
each endpoint nor pointwise divergence follows. The adversarial chain
of PR #303 is compatible with this result because its reflected endpoint
must then retain the entire band.

## Exact structure of the band

Order the band primes p₁ < … < pₖ. Use two colours, one per endpoint.
Draw q → p in colour i exactly when q < p and q divides xᵢ − p.
These are all eligible prime blockers. Cleanliness excludes primes
through D and p itself. There are two distinct levels of description.

1. **Graph.** Each prime sends at most one arrow across both colours.
   This is the only restriction on the upper triangle. Several arrows
   can land at one target, even in the same colour. The graph without
   colours is a forest, since the smallest vertex of an undirected cycle
   would need two outgoing arrows.
2. **Loss pattern.** Cross out (p,i) if it has an incoming arrow of
   colour i. Among the first j primes there can be at most j−1 crosses.
   Conversely every pattern obeying all these inequalities occurs at
   arbitrarily large clean mirror pairs. Match each cross to a distinct
   earlier source. Hall's inequalities reduce to prefixes because the
   sets of earlier sources are nested. Assign the matched edges and
   leave every other source idle.

For the graph converse, a source q sees a target p only through the
gap p−q, strictly between 0 and q. To select a colour give that endpoint
residue p−q and the other endpoint the complementary residue. The first
gap is even and its complement is odd, so it cannot hit a second prime.
To leave q ≥ 5 idle, choose the even gap 2 or 4 making the target a
multiple of 3. The case q = 3 has no larger prime in its band. The
Chinese remainder theorem realizes all choices at once.

### Reading the shape

Read the slots in prime order, one endpoint then the other. Write +1 for
a survivor and −1 for a loss. Prefix j ends at height 2j−2Lⱼ, where Lⱼ
counts losses. Its minimum is 2, so intermediate odd positions also
stay positive. Conversely strict positivity implies every prefix budget.

The following counting consequences are written arguments. Each source
has one idle option and two choices per later target. Thus there are
(2k−1)!! graphs. There are binom(2k−1,k−1) distinct patterns. Delete the
initial up step and reflect paths through their first visit to −1 to
count nonnegative walks of length 2k−1 by telescoping the endpoint counts.

More precisely, write sⱼ for the number of surviving slots at pⱼ.
Put Hⱼ = sum over i ≤ j of (sᵢ−1), minus 1. Every Hⱼ is nonnegative.
The excess over the sharp harmonic lower bound is exactly

    Hₖ / pₖ + sum over j < k of Hⱼ (1/pⱼ − 1/pⱼ₊₁).

This follows by summation by parts. Equality forces Hⱼ = 0 everywhere.
Both slots survive at p₁ and exactly one survives at each later prime.
Inductively the only free earlier source for pⱼ is pⱼ₋₁. Hence the
extremal graph is the consecutive chain with completely arbitrary
edge colours. All 2^(k−1) colourings occur.

This freedom concerns clean mirror pairs for one band. It gives no
freedom to prescribe a specific primorial, nor to choose unrelated
residues at the same prime in different bands. A pointwise proof needs
information outside this graph.
