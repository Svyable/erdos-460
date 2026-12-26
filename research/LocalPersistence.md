# Persistent rejected mass for LocalLink

See persistent_local in LocalPersistence.lean. This separates the local
condition from the uniform absolute vanishing result for Shared.
It gives no counterexample to rough divergence or full divergence.

For each integer D ≥ 128, each multiplier M and each lower endpoint
bound N, there is n > N and a binary height H with n ≤ 2^H. A single
forced root at offset one supports distinct LocalLink children of total
weight at least 1/(16D). Each child has age d > MH and is rejected in
both scans. No child satisfies Shared for **any** positive coefficient,
permitted height, or set of earlier positive marks. Each child has a
prime factor q with q^D ≤ d.

## Construction

Choose u sufficiently large, B = 2Du, X = 2^B and H = 40X. Let Q be
the primorial through 16X times 2^(4X), and take n = Q+1. The primorial
upper bound gives n ≤ 2^H and every permitted height exceeds 4X.

For primes X < p ≤ 16X and 2^u < k ≤ 2^(2u), use the mark Q−kp.
It shares p with Q, and its age d = kp+1 has quotient k on division
by p. The local inequality holds with J = 2u because

    2 H (2u+1) ≤ B X ≤ floor(log₂ p) p.

The marks are distinct because k is smaller than every prime label.
A Shared label would exceed d, though it divides a positive difference
of size at most d. Any prime q dividing k divides Q and hence the child.
It satisfies q^D ≤ X < d.

## Mass and boundary

The Chebyshev bounds in Mathlib give at least 5X/B primes in the band
for every sufficiently large B. The harmonic sum over k is at least u/2
by doubling intervals. Since d ≤ 17Xk, the total mass is at least
5u/(34B) = 5/(68D) ≥ 1/(16D).

Thus fixed positive mass can survive outside every fixed multiple of
binary height. The example is entirely removed by the preliminary test
requiring all prime factors to exceed d^(1/D). Persistence of local
links alone cannot certify a supply of sifted children.
