# One endpoint residue for all least divisors

This extends the harmonic bound in [Harmonic.lean](Harmonic.lean). Fix n.
For each p ≥ 5 select an increasing list of offsets with least nontrivial
divisor of n−t equal to p and t ≥ p. Let a be its actual first offset.

## Joint bound

Each list has two alternating lower bounds for its offsets, indexed from j = 0.

| Hit number | Lower bound |
| --- | --- |
| 2j+1 | a + 6jp |
| 2j+2 when n ≡ a+p (mod 3) | a + (6j+2)p |
| 2j+2 otherwise | a + (6j+4)p |

Take the sum of reciprocals of these lower bounds, truncated to the list
length. The theorem `joint_cap` bounds total reciprocal loss by the sum of
these caps with exactly the same n mod 3 in every list. Thus at most one
of the three classes of a+p can use the shorter spacing. Singletons are
unaffected. The theorem counts supplied lists with multiplicity.

## Proof

The quotients (n−t)/p are odd and avoid multiples of three. If the next
hit is at a+2p, the two offsets exclude two different residues for n
modulo three, leaving a+p. In the other cases the quotient must drop
by at least four. Every three successive hits span at least 6p by
`triple_gap`. Apply this separately to odd and even ranks to propagate
the initial penalty. Lean sums exact rational weights.

## Sharpness and limits

At n = 30(k+1), the first k terms of 5,25,35,55,… attain the delayed
bound. This is proved for all k. The independent check also tests two
contrasting examples.

* At n = 130, p = 5 starts 5,15,35,45 and p = 7 starts 11,39,53,81.
  The latter incurs the delay at both even ranks.
* At n = 220, p = 5 starts 5,15 and p = 11 starts 11,33.
  Both shortest gaps occur together, so a blanket pair exclusion fails.

This does not force a positive proportion of the blocked weight into
the delayed classes. The first hits depend on n, and the advantage over
the old bound is summable in the rank for fixed p. The eventual lower
bound for the whole forced-rough weight remains open.
