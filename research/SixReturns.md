# Six returns and a counterexample to any fixed return cutoff

This concerns the anchored scan in [ProblemSpec](../ProblemSpec.lean).
The two pointwise divergence questions remain open here.

## A uniform estimate at one endpoint

Choose s=0 or 1 so that n−s is even. Test each prime p from 5 through
D with p ∤ n−s at the offset s+p, assuming s+D<n. A blocker is an
earlier selected mark m, including the anchor n, with a common prime q
dividing m and n−s−p. Say a rejected probe is distant if it has no
blocker at gap 2jq with j in {1,…,6}. Write T for their total weight
using the actual denominators s+p.

[SixReturns.lean](SixReturns.lean) proves

    sum over tested primes of 1/p ≤ 100 (W(n) + T + 102).

The earlier mark n−s cannot intervene since p ∤ n−s. It is the unique
even mark including the anchor. Thus the gap is even and q odd, so it
equals 2jq. Moreover q<p and q ∤ n−s. Every blocker of a distant
probe therefore lies at gap at least 14q. This includes the odd-n case
where s=1 and the earlier mark can be the anchor.

Fix q>3. Its owner m is unique across all scales. The first six returns
have probe primes p=n−m−s+2jq. One residue class of j modulo 3 gives
multiples of 3 and is impossible. The most expensive remaining indices
are 1,2,4,5. Their total cost is bounded by

    (1/2 + 1/4 + 1/8 + 1/10)/q = 39/(40q).

Every such q is itself a tested prime. Summing once over q thus costs
less than the source sum. The label 3 and the conversion from 1/p to
1/(s+p) account for the additive slack. No assumption on the number
of missing primes is used.

The seventh return breaks this individual unit budget. At n=90052 the
owner at offset 3 holds q=5297. Its returns 1,2,4,5,7 hit the primes
10597, 21191, 42379, 52973, 74161. Their reciprocal sum exceeds 1/q.
This only refutes the individual estimate, since other labels may also
hit the same probes.

## How far one has to scan

[ReturnSupply.lean](ReturnSupply.lean) uses the pinned Mertens theorem.
For every C there are positive a and a threshold N such that for every
n≥N, taking D=floor(log₂ n)^a gives W(n)+T>C. Put L=floor(log₂ n).
The prime divisors of n−s larger than L cost at most 1 in total, by
their product bound. Mertens gives log a up to an absolute additive
error between L and L^a. Choose a before n.

In particular a bounded full subsequence would have arbitrarily large
distant rejection mass. A bounded rough subsequence would have arbitrarily
large proper mass plus distant rejection mass. Neither observation
forces a large selected weight by itself.

## Why increasing the fixed cutoff fails

[LongReturnTrap.lean](LongReturnTrap.lean) takes an arbitrary fixed J
and sets L=2(J+1). Split prime offsets p>L into classes modulo L!.
Some class carries as much reciprocal mass as requested. Let b be its
common residue modulo L. It is odd and between 1 and L−1.

Prescribe n even. For odd primes q≤L choose n to avoid both b and the
probe class modulo q. For L<q≤D prescribe n=b modulo q. Then b is rough
and selected. Any prime q witnessing rejection of a probe exceeds L
and divides p−b. Its owner is b by uniqueness. Since L and q are
coprime, Lq divides p−b, exceeding Jq in size.

For any selection d>b through D, all prime factors of d−b are at most L,
or the selection would collide with b. The smooth-number sum from
[CumulativeEscape](CumulativeEscape.lean) bounds the selected weight
on (b,D] by 2^L. Thus all but bounded weight of the probes must be
rejected at long gaps. The same endpoint works for every probe in the
finite class. For a fixed J the prefix bound is independent of the
requested mass and height. The CRT construction gives no upper bound
after D and does not tie D to a prescribed power of log n.
