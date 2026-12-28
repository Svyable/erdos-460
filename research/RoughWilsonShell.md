# Growing-scale sharpness for the forced-rough shift tariff

For prime (q=2L+1), (L\ge3), put (F=(2L)!), (n=q+F^2). Every prime up to (2L) divides (F); Wilson gives (F^2\equiv1\pmod q). For (L+1\le a\le3L), the only rough offset is (2L): away from (q,q\pm1), a prime factor of (|q-a|\) certifies nonroughness, at (q) use two, and at (q+1) use (q). At (q-1=2L), the translate is (F^2+1), with no prime divisor at most (2L). Here roughness is the native Erdos460.Rough predicate.

The shift (h=L-1) on the shell ([L+1,2L]) has exactly two disagreements at (L+1,2L). The selected rough weight in the expanded shell is (1/(2L)), and their ratio is (1+2L/(L+1)\to3). Thus lowering the uniform factor three cannot be justified just by excluding fixed shells. This is a forced-rough-set construction, not a full greedy-set sharpness claim at growing scales and not a bound on total rough weight at the endpoint. Infinitely many odd primes supply unbounded scales.

Independent exact integer audit: 76 primes 7–401, 14,202 window offsets, no mismatches. Candidate Lean verification: dedicated warning-fatal build, ten axiom reports and module replay; results must be checked on the exact head before claiming certification.
