# Moving windows at a single endpoint

Fix n ≥ 2 and put L = 1 + log n. Write R(n) for ProblemSpec.forcedWeight.
A mark m at distance d = n − m is rough at age u if all its prime
divisors exceed u. R counts marks rough at age d, with weight 1/d.

For each positive u with 2u < n, set

    w = min(u, floor(u log u / L²)).
    M(n) = sum over u of #{0 ≤ i ≤ w : n − u − i is rough at u} / (u (w + 1)).

The width in each summand depends on u. WindowMean.mean_bounds (in
namespace Erdos460.HeightSpine) proves, for every n,

    R(n) − 3 ≤ M(n) ≤ R(n) + 2.

There is no average over n. The result allows different widths on all
scales simultaneously and includes ages with width zero.

## Why the comparison holds

* Put g = d − p for every prime p dividing m with p ≤ d. At fixed g,
  each p determines m uniquely and divides n − g. Their product divides
  n − g. Thus the sum of log p at g is at most log n. Multiplying by
  1 / ((g + 1)L²) and summing over g costs at most one.
* A mark rough at u but expired at d = u + i has a prime u < p ≤ d.
  Then g + 1 ≤ i ≤ u log u / L². Its charge covers 1/d. This argument
  also works with only the active primes belonging to earlier greedy
  owners, using the actual greedy history (HeightSpine.full_iff).
* With a nondecreasing shift h(u) between 0 and w, all d = u + h(u)
  are distinct. Replacing 1/d by 1/u costs at most one in total.
  The skipped distances cost at most three by comparing harmonic
  sums, including the tail from n/2. These give schedule_bounds.
* Couple all ages by a single j uniform in [0,J), J = (n+1)!.
  The shift floor(j(w+1)/J) is nondecreasing in u and uniform on
  [0,w] at each age because w+1 divides J. Average the two inequalities.
  The factorial is only a common denominator in the proof.

Independently choosing a successful shift for each age can count the same
mark repeatedly. At n = 4096, even a smaller certified width yields
4.26427 against R = 2.25768, violating the upper comparison. The test
in check_height_spine.py checks this with exact fractions.

## Open implication

MeanSupply requires that for every real C there is N such that M(n) > C
for **every** n ≥ N. The theorem mean_iff proves equivalence to (iii),
and mean_both derives (iii) and (i) from this explicit premise for
either anchor convention. No lower bound proving MeanSupply is claimed.
