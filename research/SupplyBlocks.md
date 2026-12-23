# Common rough marks in every translated block

Fix any real threshold C. There are natural K and H₀ such that, for
every H ≥ H₀ and every M ≥ 0, some integer n satisfies

    M+H < n ≤ M+H^K.

There is a **single set** S of distinct marks m > M with total weight
∑ 1/(n−m) > C, all of which are rough at every time n−H through n,
always with age strictly greater than H. In particular every endpoint
of this run exceeds C in both the forced sum and the selected weight
left after the earlier-collision filter, in either convention.

The same run fits in the last H^K steps before any target N ≥ H^K
by setting M = N−H^K. If also N ≤ 2^H, the marks meet the age and
height requirements for transfer at the run's endpoint. This does
not say that n lies within H of N.

## Argument

The existing one-class beta sieve works in an interval of length X
starting at any integer. We carry that start through the proof of
the rough-number asymptotic, retaining its original start-one statements.
Thus there are absolute c > 0, U and Y such that for every d ≥ Y,
X ≥ d^U and L ≥ d, at least cX/log d endpoints in (L,L+X] have
n−d rough at age d. This uses the mark interval [L+1−d,L+1−d+X).

Take a = H². On each shell (a,a⁴], the sum of 1/(d log d) is at
least 1/4 by the harmonic bounds. Repeat with a replaced by a⁴.
Choose k with ck/4 > C and put B = (H²)^(4^k), X = B^(U+1), L = M+B.
Sum the preceding count with weight 1/d over H² < d ≤ B and swap
the sums. Some n has total exceeding C. Distinct d give distinct
marks m = n−d > M. Moving back by at most H preserves roughness and
only increases the weight. The stated power is K = 2·4^k·(U+1)+1.

## Limitation

The interval length is essential. For every H there are arbitrarily
large M divisible by all integers up to H. If n ≤ M+2H and m > M
has age greater than H, then m−M < H. A prime factor of m−M, if any,
also divides m and prevents roughness. Only m = M+1 can contribute,
so weight greater than one is impossible under this internal-mark rule.
This tests a shorter block without an upper bound on M. It does not
disprove a logarithmic-window theorem with a height restriction.

The pointwise problems (iii) and (i) remain open here. A lower bound
at the prescribed endpoint, or an argument covering the possible gap
from this run to that endpoint, is still needed.
