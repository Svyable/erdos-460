# From rejected probes to actual later selections

The targets are the anchored `ProblemSpec.FullDiverges true` and
`ProblemSpec.RoughDiverges true`. Both remain open. The results below
are pointwise. Neither the average over endpoints nor a finite
verification is used to infer an infinite tail.

## The new implication

Put s = n mod 2. For an arbitrary positive integer K and any real C
there exist a > 0 and N such that at every n ≥ N we may use

    D = floor(log₂ n)^a,  T = D^K.

Probe offsets d = s+p for primes 5 ≤ p ≤ D missing from n−s. Ignore
any probe with a blocker payable by [the height bound](HeightCharge.md).
There are two simultaneous conclusions for that same D and n.

* **Four returns.** Keep only rejected probes for which every earlier
  blocker q lies at gap at least 10q and there is a later selected proper
  mark sharing a prime q' with the rejected mark n−d. Require further
  that q' > d or that a power of q' above T divides n−d. Then
  W(n) plus the sum of 1/d over these probes exceeds C.
* **Six returns.** Require gaps at least 14q, the original distant test.
  The same conclusion holds if we also permit a probe with an earlier
  blocker q satisfying 14q ≤ d < 100q and q^k dividing n−d for some
  k > K. The formal alternative requires q^k > D^K, which implies
  k > K since q ≤ D.

Here W is the actual selected weight. The later mark m has m < n−d,
so its selected offset is b=n−m>d. Rejected probes are weighted at d.
The unpaid difference between 1/d and 1/b is essential.

## Proof in three steps

1. **Find a prime.** Call a prime q dividing n−d a key if q>d or
   some power q^j > T divides n−d. For each row with no key,

       log(n−d) ≤ ω(n−d) log T,

   where ω counts distinct prime factors. For a fixed q the offsets
   d ≥ q lie in one residue class. The bins floor(d/q) are distinct
   and positive, so their total weight is at most H_(s+T)/q.
   Summing over q shows that the weight of all keyless rows is at most
   H_(s+T)^2 log T / log(n−s−T). This is eventually at most one.
   See [PowerWindow.lean](PowerWindow.lean).
2. **Look both ways.** Every key belongs to an actual owner in the
   anchored scan. A later owner is necessarily proper, since the
   shared prime divides the positive gap. An earlier owner implies
   q ≤ d and hence q^j > T. This can happen on only one probe per q.
   Two such probes would have a nonzero difference at most D divisible
   by the smaller of the two powers, which exceeds T ≥ D.
3. **Pay once.** Modulo three, the first four even returns cost at
   most (1/2+1/4+1/8)/q. One additional earlier-owner row at gap
   at least 10q costs at most 1/(10q). The total coefficient is
   39/40. With six returns the first charge is already 39/40,
   so pay only the additional rows with d ≥ 100q. The total is
   197/200. Both coefficients are below the 99/100 conversion from
   prime weight to offset weight above the fixed small cutoff.
   The label 3 has a separate constant budget. Mertens and integer
   height supply arbitrarily large prime weight by choosing a first.
   See [FutureTransfer.lean](FutureTransfer.lean).

## Which later marks could still fail to pay?

[FutureDelay.lean](FutureDelay.lean) removes every four-return probe
having even one eligible later owner with ω(m) b ≤ B d. Each q can
serve at most two probes, one first hit and one separating power.
Thus the removed mass is at most 2B W. For every fixed B the preceding
divergence alternative still holds after this removal.

[FutureLoad.lean](FutureLoad.lean) gives a separate test using all
later shared primes. Sum 1/d over the four-return live probes linked
to m. Removing every probe with even one later linked owner whose
sum is at most B/b costs at most B W. Consequently on any bounded
full subsequence arbitrarily large probe weight must remain where
every possible later linked owner exceeds that threshold.

The two tests concern different filtered sets. Neither supplies a
uniform bound for the surviving weight. For a bounded rough subsequence,
the proper selected weight may itself supply the balance by the exact
full/rough/proper split.

## Controls

[check_future.py](check_future.py) replays n from 6 through 1500 with
D=floor(n/3). At n=123 the probe p=41 reaches 81, whose only prime
already belongs to the anchor. At n=171 it reaches 129 and the prime
43 has a later owner. These are the first two types in that sweep.
They distinguish a local implication from the aggregate theorem.
