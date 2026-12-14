# Can a bounded endpoint force many bounded neighbours?

Strict anchored Erdős 460. Lean 4.36.0, core only. The results below separate
a valid propagation inequality from two obstructions. They leave pointwise
divergence and existence of an infinite bounded subsequence open.

## Exact transfer and the counting question

At endpoint n, start with the mark n. In order of positive offsets d<n
accept n-d if it is coprime to every earlier selected mark. Write W(n) for
the sum of 1/d over accepted offsets. An offset is self-rough when every
prime dividing n-d exceeds d. This includes the unit. Such offsets must be
accepted, because a common prime with any earlier mark divides a positive
gap at most d. Call the remaining accepted offsets proper.

For a forward shift h define B(n,h) as the sum of two disjoint costs in
the actual scan at n+h.

* Every selected offset through h.
* Every proper selected offset strictly above h.

If d>h is self-rough at n+h, the identical mark has offset d-h at n.
It is self-rough there and its old weight is at least its new weight.
Thus for every n>0 and every h, including h=0,

$$
 B(n,h)\le W(n+h)\le B(n,h)+W(n).
$$

More generally the entire rough tail starting at h+a is dominated by the
old rough tail starting at a, for every a>=1. These are `transport`,
`propagate` and `sandwich`. For an arbitrary family of shifts from
uniformly bounded parents, bounded child costs are equivalent to bounded
B on that family (`bounded_family_iff`).

In any block of shifts h=b,...,b+H-1 the following inequalities hold,
where each count ranges over the same shifts.

$$
 \#\{W(n+h)\le u\}\le\#\{B(n,h)\le u\}
 \le\#\{W(n+h)\le u+W(n)\}.
$$

Also, when U<=b, every shift with B(n,h)<=u already has self-rough
weight at most u in [A,U] at n+h, for every A. This ceiling needs no
assumption at n. See `count_sandwich` and `prefix_ceiling`.

**Implication for the previous attack.** In the block [H,2H) the
concentration window in [LateMoment.md](LateMoment.md) for a fixed
budget u fits entirely below H for large H. Its strict rough lower
estimate alone therefore bounds the proportion of cheap corrections
by exp(-c_u log H log log log H / log log H), uniformly in n.
This particular consequence uses the written asymptotics. It shows why
an estimate for inherited marks cannot by itself supply enough shifts.
The missing input would have to exploit a bounded parent's arithmetic
to force a sufficiently large exceptional set of new prefixes as well.

## Two simultaneous obstructions

For any natural numbers H,A,C there is Y such that for every M>Y+H
divisible by all primes through Y the following hold (`barrier`).

1. At M and M+1 no offset from 3 through Y is selected.
2. For every 1<=s<=H, at M-s the rough offsets in [A,Y-s] alone weigh
   at least C. In fact the **full** rough sum at M-s exceeds or equals
   the full rough sum at M plus C.
3. For every 2<=s<=H, at M+s the proper offsets in [A,Y] alone weigh
   at least C. The full greedy sum there is at least its own full rough
   sum plus C. There is no self-rough offset in [s+2,Y].

In particular, for every H,A,C and arbitrarily large M we can make
**all** shifts h=1,...,H from M+1 pay more than C in proper offsets
starting at A+H+1, strictly beyond the incoming h marks.
This is `no_uniform_repair`. The two centers are quiet only through Y.
It would be an error to infer either full cost is bounded.

The same prime labels work on both sides. Take primes p>H+A+2 below
z with large reciprocal sum and put Y=z+H. The mark M-p has offset
p-s on the left, where it is self-rough, and p+s on the right, where
the only possible earlier collision is at the rejected mark M. On the
right it contributes at least 1/(2p). On the left the part of the
central rough sum beyond Y transfers backwards into a disjoint tail.
The central prefix costs at most one. The proof uses the repository's
[ShiftTail](shift-tail/ShiftTail.lean) for individual marks.

The prime supply is proved in core Lean. Given a cutoff u, choose even
q divisible by every prime through u. The harmonic sum on 1+qj becomes
at least two by grouping j in dyadic blocks. Use the previously proved
[free_bound](SharedPrimeBudget.lean) at n=q+1 with the auxiliary
predicate T(i) iff i differs from 1. That inequality requires no packing
hypothesis. Each prime through u is then a premium prime, so the sum
over remaining primes must be at least 1/3. Iterate on disjoint blocks.
This is an independent use of the deterministic inequality, with no
input from the exchange counting theorem.

## What fails for full greedy sums

For any H,A,C there is L such that for every n>=2L both [n-L,n) and
(n,n+L] contain H consecutive endpoints of full cost greater than C.
In the right block even the proper offsets at least A exceed C.
The proof of `holes` locates nearby wheel multiples on each side.
This rules out propagation to an entire growing interval with a fixed
budget, subject to the existence of arbitrarily large bounded parents.
It does not rule out propagation to a scattered subset.

There is a small exact falsifier to monotonicity of the aligned greedy
tail. For the shift 31 to 32, the weight from offset 5 at 32 minus the
weight from offset 4 at 31 is 3735506/12059775, greater than 3/10.
These tails run to the respective final offsets. The example concerns
the shifted tail inequality, not an absolute bound on adjacent jumps.

## Replay and provenance

Run `bash research/check-amplification.sh`. Set `DEEP_REPLAY=1` to
include fresh, paranoid and independent export checks. The temporary
flat import re-exports the actual acquisition module so that the older
ShiftTail source can be compiled unchanged. A deterministic gcd test
checks transfers, counts, left and right witnesses and the falsifier.
The earlier [common-tail argument](common-tail/README.md) treats
adjacent full jumps by a different averaging argument. No analytic
claim from it enters this proof. No priority claim or solution to the
full conjecture is made.
