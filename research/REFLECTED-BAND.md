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
