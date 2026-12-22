# Uniform intervals and a sparse-class obstruction

For fixed real C, the proportion of endpoints in [x,x+H) where the rough
weight or **any** valid full greedy weight is at most C tends to zero as H
grows, uniformly in x. See [low_banach](ExpiryBanach.lean). The two greedy
conventions are covered simultaneously.

## How much can we discard?

Fix L and an arbitrary function f from naturals to naturals tending to infinity.
Keep only offsets L ≤ a ≤ f(n) with 1 ≤ a ≤ n−2 and least prime factor of
n−a strictly greater than a⁴. Demand distinct values of
(n−a) + minFac(n−a). A successful packet is a subset with reciprocal sum
strictly greater than C.

[slow_prefix](ExpiryBanach.lean) gives a periodic cover of all failures,
with arbitrarily small relative size. In particular, the failures have upper
Banach density zero, even in the index of each fixed positive-step progression.
No monotonicity or rate of growth is assumed for f.

The key is to transport **successes**. Choose a lower cutoff B large enough
to make the collision estimate 4/B small. Choose a finite prefix through J
with fourth-power score usually greater than C+B by the bounded variance
and growing mean. Choose K so f(n) ≥ J for n ≥ K. Finally choose Y ≥ J⁴
large enough that (J+K+2) times the sieve product V(Y) is small.

On the period P = Y#, discard the following representatives.

* The initial J+K+2 positions.
* Low scores.
* The collision cover from [Distinct](Distinct.lean).
* Representatives with an offset through J whose translate has no prime divisor ≤ Y.

The last set costs at most J V(Y) in relative size by the one-offset count.
At every remaining representative all the needed least factors are visible
modulo P. Lifting adds the same multiple of P to every expiry time. Discarding
offsets below B costs at most B. This proves [thin_cut](Banach.lean).
For H ≥ P, each residue appears at most H/P + 1 times in an interval of
length H. This yields the uniform bound.

## Why a sparse progression still needs a pointwise argument

Set L = D+1 and f(t) = floor(log base 8 of t). For every D > 0, r ≥ 0 and
C ≥ 0, [sparse_separation](ExpiryBanach.lean) says that the failed indices
on t = r + Di have upper Banach density zero **and are unbounded**.

Indeed, [empty_block](ExpiryBarrier.lean) takes N = Q times Z#, with Q a
large multiple of D and Z = Q+D. For 0 ≤ h < D, t = N+h is below 8^Z
by the elementary primorial bound. Whenever D < a ≤ Z, a−h lies between
2 and Z, so its least prime divides both N and a−h, hence t−a.
Thus even ordinary rough offsets are absent throughout that range. The
block meets every class, and Z can exceed any prescribed fixed cutoff.

The [sparse_close](Distinct.lean) implication still asks for one D per C
with **every** sufficiently late class member successful without the upper
cutoff. The construction leaves the mass at larger offsets completely
undetermined. Both pointwise questions (iii) and (i) remain open here.
