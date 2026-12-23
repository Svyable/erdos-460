# Large symmetric tails can give arbitrarily little at the middle

Fix a real target C, a positive integer J of scales, and an integer q ≥ 1.
For **every sufficiently large n**, there are J symmetric pairs of
windows of radius floor(log₂ n), at distances hⱼ in [4ʲB, 3·4ʲB] for
j = 0,…,J−1. Here B is the height-dependent bound in [Pincer](Pincer.md).

A fixed set Sⱼ of marks pays more than C beyond the log₈ cutoff throughout
each left window. A fixed Tⱼ does the same on the right. Every right mark
is strictly between n and 2n. Grant the midpoint every left mark and also
the reflection 2n−m of every right mark, with no coprimality requirement.
Even counting repeat contributions across scales, the total reciprocal
weight at n of these sets is at most 1/q.

See [many_midpoint_barriers](HeightEndpoint.lean) and the
[finite weight argument](Midpoint.lean).

## The proof in three steps

1. Keep the upper edge of every sieve band. A search of length H only
   uses bands with 2^(6b²) ≤ H. Thus every contributing offset is at
   most 2^b ≤ √H. Shifting the endpoint backwards only shortens it.
2. Run the two searches with outer length D = 4ʲB. Each set is within
   u = floor(√D) of its own center. Reflect the right set. Both sets now
   fit in the single interval [n−hⱼ−u, n−hⱼ+u]. Even the entire interval
   has weight at most (2u+1)/(hⱼ−u). For u ≥ 4Jq+2 this is at most 1/(Jq).
3. The explicit growth estimate ensures 4·4^J B ≤ n eventually, and B
   eventually exceeds (4Jq+2)². Sum the J bounds at this same n.

This is an existence result about witnesses. It rules out deducing a
positive midpoint payment from arbitrary such pairs by direct reflection.
It gives no upper bound on the other rough or greedy marks at n.
A proof might select different witnesses, exploit arithmetic information
outside their supports, or make a sufficiently dense collection of
different displacements pay. Questions (iii) and (i) remain open here.
