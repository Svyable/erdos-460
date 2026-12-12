# Exact primorial prefix sieve and expanded strict-middle factor transfer

Parent: `e5a37cbd8ea35073ecc7b8a9147048906c28131d`.
Branch: `research/primorial-prefix-escape-20261212`.

## Main mathematical advance

For the actual executable `CausalCut.primorial Y`, Lean 4.36.0
certifies both directions of the trial-division prime test:

    CausalCut.primeTest p = true ↔ Atomic p.

Every c≥2 has an Atomic divisor; every Atomic p≤Y divides the
product of all primeTest-positive p≤Y. Consequently every
2≤c≤Y shares a nontrivial factor with the exact primorial.

The true anchored greedy scan excludes ALL offsets c in 2..Y.
In fact the same fact holds for *any* anchor n divisible by
the primorial P(Y), with no random-model or unproved
prime distribution assumption.

The prefix structure is now exact, not merely one-sided:

    EarlyOwned n Y p ↔ (p ∣ n ∨ p ∣ n-1)

whenever P(Y)|n, n≥2 and Y≥1. Offset 0 is always anchored and
offset 1 is ALWAYS selected. Thus the only factors p with
an early owner at or before Y are those dividing n or n-1.
These are the sole compulsory early-reservation exclusions.

## Expanded strict-middle charging

The parent theorem from `rough-cofactor-supply/Middle.lean`
required n % p > Y. But for P(Y)|n, a prime factor p
with 2≤n%p≤Y cannot have its only possible early owner
selected, since that offset is anchor-blocked.

New theorem `primorial_multiple_certified_middle_mass`
therefore REPLACES that residue restriction with

    p does not divide n-1

in the presence of P(Y)|n and the earlier certified
local-factor deadline. More explicitly, for pairwise-coprime
(p,b), p≥Q>0, b²<n, with a full certified local-factor
deadline and p not dividing n-1:

    sum floor(K/b) ≤ R * scaledWeight(K, Middle(n,Y))

when n<Q^(R+1). The owner is constructed by the existing
causal factor-deadline theorem; no owner map is assumed.

`primorial_rough_product_middle_mass` specializes to
n-b=p*q with p Atomic and q having no nontrivial factor
≤b. Both versions are Lean-certified for exact P(Y),
and the general certificate theorem for ALL multiples
n of P(Y).

## Adversarial finite test

`replay.py` independently generates actual greedy scans,
trial factors, and first certified deadlines for
seven exact primorial anchors Y=5,7,11,13,17,19,23,
plus five nontrivial primorial multiples. It verifies
that no offsets 2..Y are accepted; that every qualifying
deadline p has an actual middle owner c with Y<c≤b;
that p>Y (for prime p); and all predicted multiplicative
capacity inequalities hold for a range of Q.

At exact Y=23, n=223092870, D=14936:
* previous residue-restricted supply: 1476 distinct primes;
* certified prefix-screened supply: **1494** primes;
* recovered: 18 primes, 5,942,644,119 units of scaled cost
  (K=2^36), versus middle cost 59,840,786,178;
* 374 certificate factors satisfy p≤b, confirming the proof
  is not solely for globally forced rough translates.

For primorial multiples, additional factors are also recovered
(e.g. Y=17, multiplier=2 gains 14).

This supplies genuine but MODEST additional finite charge.
The additive high-prime regime Q>D is unchanged: those p
already had n%p>Y. The new gain is in smaller factors,
where owner multiplicity becomes central.

## Still missing

The uniform analytic supply theorem:
find for each sufficiently large Y (or ultimately for
all large n) enough certified factor deadlines to
force the required unbounded reciprocal weight, after
the multiplicity R loss. Neither growth nor a valid
all-n upgrade from primorial middle divergence is
established here. Counts for n≤223092870 and selected
multiples do not certify asymptotics.

## Reproduce

    bash research/primorial-prefix/check.sh
    python3 research/primorial-prefix/replay.py

The Lean build checks every dependency in an isolated OLean
directory, warns as errors and prints axioms.
The replay refuses to run with Python -O (assertions disabled).
Only standard axioms propext, Classical.choice, Quot.sound.
No sorry or custom axioms.
