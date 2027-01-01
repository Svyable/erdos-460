# Erdős 460 · large consecutive values and bounded rough prefixes

This package studies parts (i) and (iii) of [Erdős 460](https://www.erdosproblems.com/460). Neither question is resolved. The target in each case is a limit as **all** integers n tend to infinity, with every positive selected offset strictly below n included. All claims here use the anchor 0.

## Main result

For every real T and every block length k there is an integer Q > 0 such that for every j ≥ 1 the full anchored sum and the proper sum both exceed T at every endpoint from jQ+2 through jQ+k+1. See `FiniteExceptions.consecutive` under the namespace `FCReference.Erdos460`. The dependence of Q on k and T leaves gaps between the blocks.

The mechanism is a uniform dichotomy. Fix a positive offset c. Suppose at most s primes through B < n fail to divide n−c. On c < a ≤ B, rough weight is at most 2ˢ. The same bound holds for all selected weight in that interval if the scan accepts c. If the scan rejects c, the proper weight in that interval exceeds any fixed threshold once B is sufficiently large in terms of c, s and the threshold alone.

The exceptional primes can move with n. The result is formalized as `FCReference.Erdos460.FiniteExceptions.dichotomy`, with a limit theorem `rejected_limit`. Read [the short mathematical argument](FiniteExceptions.md) for the proof and the precise remaining gap.

## Exact classification for an odd centre

Fix an odd integer \(c>1\). Suppose \(n>B\) is even and \(n\equiv c\bmod q\) for every odd prime \(q\le B\). Every finite set of these constraints is realized arbitrarily far out by adding an odd multiple of the product of those primes to \(c\).

* For \(c<a\le B\), the rough offsets are exactly \(a=c+2^k\), \(k\ge1\). Their weights after \(c\) sum to at most one, so the entire rough prefix is at most \(H_c+1\).
* For \(3c<a\le B\), the selected proper offsets are exactly \(c+2p\) with prime \(p>c\). In particular, for every such fixed \(c\) the full sum and even the proper sum tend to infinity on any sequence of these even endpoints whose cutoff tends to infinity.
* One fixed \(c\) among 271129 and 271577 gives unbounded selected proper mass just from composite offsets divisible by 3. Every prime offset \(c<t\le B\) at these endpoints is coprime to n and has \(2P^-(n-t)<t\). Thus for every complete shell \([A,2A)\) in this interval the prime tests fail together. The inequality uses each shell's own lower endpoint.

## Proof

Even positive offsets collide with zero. For odd \(a>c\), every odd prime \(q\le B\) divides \(n-a\) precisely when it divides \(a-c\). Since \(a-c\) is even, having no such prime factor is equivalent to its being a positive power of two. This proves the rough support. Rough offsets enter the scan because any common prime with an earlier offset divides their difference.

The centre itself is rejected. An odd prime factor of \(c\) divides \(n\) and \(n-c\) whenever the centre is in the prefix. At \(a=c+2p\), any common prime with an earlier selected offset must divide \(2p\) and be odd. Thus it must be \(p\). For \(p>c\), the only possible earlier offsets are \(c\) and \(c+p\), both rejected. The weight paid is at least \(1/(3p)\).

Conversely, suppose a selected proper offset \(a>3c\) has a prime \(p\le a\) dividing \(n-a\). That prime is odd, so \(2p\mid a-c\). If \(d=c+2p<a\), the only possible earlier conflict for \(d\) is via \(p\). Such a conflict is impossible since it would have also rejected \(a\). Hence \(d\) is selected and itself rejects \(a\), a contradiction.

To isolate composite offsets, use the two stated centres. For prime \(p>271577\), exactly one of the two integers \(c+2p\) is a multiple of 3. The two corresponding prime reciprocal sums add up to a divergent prime tail. At least one is unbounded, and monotonicity gives the asserted limit for a fixed centre. This proof does not decide which centre.

For both centres the gcd of \(c+2^j\) with \(2^{24}-1\) is between 2 and 241 for all \(0\le j<24\). Periodicity of the powers proves that no \(c+2^k\) is prime. Thus for every prime \(t>c\) through B the integer \((t-c)/2\) has an odd prime divisor, which also divides \(n-t\). This is the exponent-reversed form of a classical Sierpiński covering recorded by [Cowles and Gamboa](https://arxiv.org/pdf/1110.4671#page=6).

## The open step

The estimate on rough weight ends at B. The construction gives no uniform upper bound for the contribution from \(B<a<n\), so it cannot refute (iii). The growing proper mass proves (i) only along the specified class. General endpoints need not approximate any one of these centres. In particular this proof says nothing decisive about the full sum on primorials.

## Files and provenance

* Start with FiniteExceptions460.lean for the reference scan, uniform dichotomy, rejected-centre limits and consecutive blocks. The first ingredient is the core-only forced_owner lemma in SparseCentre.lean.
* OddCentre460.lean contains the real sums, exact classification, an elementary proof of divergence of prime reciprocal tails, and the separation at one fixed odd centre. The main declarations are in FCReference.Erdos460.OddCentre.
* The ten elementary modules use Lean's standard Init library. They also prove the odd-centre estimates by a second argument using integer weights floor(K/a). Any common multiple of all denominators gives exact weights. The real-sum statements are checked separately in the two Mathlib modules. Prefix correspondence, including the unconditional first selection, is proved in prefix_matches.
* check.py gives numerical controls using a gcd scan, a separate residue scan, rational checks and varying sets of exceptional primes. The decimal sums are descriptive. ExceptionProfile.md is a separate paper argument using the prime number theorem. It is outside the Lean claims.
* The seven definition bodies in OddCentre460.lean come from [Svyable/erdos-460](https://github.com/Svyable/erdos-460/blob/62c0edca5bcef09456d441293ca37e829d07bea8/FC460Reference.lean). They match [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/374e25f372e307c1ba4b994f8cceec6167619b39/FormalConjectures/ErdosProblems/460.lean). The reference namespace and imports differ.
* The elementary model and basic lemmas adapt [AcquisitionFixedPoint.lean](https://github.com/Svyable/erdos-460/blob/b8239c46c9c78dba60356739499300e62af9ea51/research/AcquisitionFixedPoint.lean). The smooth-support induction, harmonic and geometric estimates adapt material from the same repository, including CumulativeEscape, ExceptionPincer, ShiftTailWeight and QuarterWeightWall. The MIT and Apache licenses are included.

## CI and local audit

In this checkout with the pinned Mathlib cache available, run

```bash
bash research/finite-exceptions/replay.sh "$PWD"
```

The script checks the seven definitions, builds twelve modules in a temporary directory with warnings fatal, replays each using Lean's kernel checker, audits 42 named declarations and runs the numerical controls. Run `bash research/finite-exceptions/replay-core.sh` to check the ten elementary modules without Mathlib.

This is a research candidate for parts (i) and (iii). The elementary declarations are isolated from the rest of the project in a temporary import path. Do not combine these stand-alone copies of Acquisition and FCReference with their original modules in a single import graph. No mathematical priority, Comparator certificate, public registration, third-party review or upstream acceptance is claimed.
