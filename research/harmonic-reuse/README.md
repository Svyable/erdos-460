# Reciprocal loss for one least divisor

Fix an endpoint n. List any increasing offsets a with p ≤ a < n and
least divisor of n−a greater than one equal to p, for a fixed p ≥ 5.
The offsets can come from arbitrarily many disjoint bands.

If L > 0 is a lower bound for the offsets, their sum of reciprocals
is bounded above by the sum over the same number of terms of

    L, L+2p, L+6p, L+8p, L+12p, L+14p, ...

In particular take L = p, or the actual first hit. The bound uses a
single ordered list at the same n, so each additional band continues
where earlier bands left off.

## Proof

Write n−a = pu. Every u avoids multiples of 2 and 3 by minimality
of p. Two different u differ by at least 2, and three span at least 6.
Strip off the first two offsets and increase the lower bound by 6p.
The comparison holds term by term and Lean sums exact rationals.

For p = 5, n = 30k + 10 realizes equality on the first k displayed
slots with L = 5. Indeed n−a is 5 or 25 modulo 30. This proves
sharpness for arbitrary finite packets, without asserting that all
hits before n must be used. The same sharpness need not hold for
each larger prime.

## Scope

This is a standalone arithmetic lemma for the forced-rough question.
Hit encodes an activated least nontrivial divisor directly. It is not
a predicate for greedy rejection. A nonrough translate has such a
divisor, but the cases p = 2 and 3 and the simultaneous sum over p
remain separate. No conclusion about RoughDiverges true follows yet.

Run python3 check.py and, with Lean 4.36.0, run

    lean -DwarningAsError=true -o Harmonic.olean Harmonic.lean
    LEAN_PATH=. leanchecker --fresh Harmonic
