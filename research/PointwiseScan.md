# Exhaustive forced-rough minimum enclosures through 2^22-1

Run 2026-12-06 (local date). This is finite numerical evidence, not an asymptotic proof or a certified Lean computation. Reproduce with Python, NumPy and Numba:

    python scripts/scan_pointwise.py > output.csv

Compare integer fields with research/data/pointwise_scan.csv. SHA256 of
the executed source: 9d143c28e62b2084375496ffe326783be4c9eec3c7dd63877e7dd1c813e96008
and output (CRLF CSV): 3aaea10138b49646d642d788d0f6b77f341004193c584d20910bafa6fca3050e.

The algorithm precomputes least prime factors, partitions offsets into
blocks [a,b] with b=a+floor(a/16), and computes for every n a lower
bound by counting m=n-d with a<=d<=b and P^-(m)>b, multiplied
by floor(2^40/b)/2^40. Upper bounds use P^-(m)>a and
ceil(2^40/a)/2^40. Integer arithmetic rounds outward. Each block
count is a difference of cumulative sums. The special case m=1
is always rough. Complexity O(N log N) for fixed ratio divisor.
Every integer from 256 through 4,194,303 lies in a reported complete
dyadic block. For each block the minimum of the pointwise lower
enclosures is a lower bound for the actual rough minimum; an exact
fixed-point upper enclosure at a candidate is an upper bound for
that minimum. The minimizer itself is not certified. The algorithm
checks the greedy sum against independent gcd scans for n<=100 in
both conventions. Full greedy sums are evaluated only at selected
rough-minimum candidates, not minimized across each dyadic range.

For example, on [2^21,2^22-1], the minimum rough sum lies between
2165584240550/2^40 and 2195118225569/2^40, about [1.969587,1.996448].
The upper certificate comes from n=2107560, where full greedy weights
are approximately 3.550805 (no zero) and 2.358228 (including zero).
All inputs in that range have full weights at least the rough
minimum lower bound, in either convention.

The slow and nonmonotone growth of the dyadic minimum enclosures
does not determine their limiting behavior. The experiment is a
diagnostic for the pointwise question, not evidence of a bounded
infinite subsequence. The current mathematical attack is described
in PointwiseHeightBudget.md.
