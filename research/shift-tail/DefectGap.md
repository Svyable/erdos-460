# Missing primes at a rejected center

Fix a lower cutoff B and a real C. There is a finite Y > B such that
for every M > Y divisible by every prime in (B,Y], and every s in [0,B]
rejected in the anchored greedy scan at n = M+s, the selected weight
through Y exceeds C. No congruence is imposed at any prime through B.

Take d to be the product of primes at most B missing from M. Then
d ≤ D = (B+1)^B. For each prime B+D < p ≤ K test the offset s+dp.
Choose Y = B+DK+1, so the test is strictly inside the scan.
Any prime q ≤ s+dp dividing M−dp must divide M, since otherwise
q ≤ B and q divides d, a contradiction. Hence q divides dp, and
coprimality of M and d forces q = p.

Thus either the test succeeds or an earlier selected offset owns p.
In both cases this gives a selected a = s+jp with 1 ≤ j ≤ d.
Indeed a is congruent to s mod p, s < p, and s was rejected.
Two distinct target primes cannot give the same a, since each exceeds d.
Their combined weight is at least the sum of 1/p over these primes
divided by D+1. Choose K by divergence of the prime reciprocal series.

Iterating with the previous Y as the next B forces a distinct missing
prime in each interval whenever the full weight is at most C. In
particular any fixed number of exceptions through a growing cutoff is
allowed for divergence at bounded rejected centers. The missing primes
can vary with the endpoint.

The rejection premise matters. For M = 6, s = 0, p = 2 and d = 1,
offset zero already owns 2. There is no positive selected multiple of 2
through 2. At a primorial endpoint every bounded positive offset beyond
1 eventually fails, but subtracting such an offset generally destroys
the prime divisibility hypothesis. This leaves the unrestricted full
question open. The recovered offsets need not be rough.
