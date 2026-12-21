# Two anchored endpoints and simultaneous regeneration

Target: Erdos460.ProblemSpec.FullDiverges true. The results below do
not establish an eventual lower bound at every endpoint.

## The actual primorial

Let Y ≥ 2 and let Q be any multiple of the primorial through Y. Index
the two scans by the same translate m = Q−d, with 0 < d < Q. Its offset
is d in the first scan and d+1 in the second. The latter also selects Q.

Through d ≤ 3Y, the scan at Q accepts m exactly when m is coprime to Q
and, unless m = Q−1, to Q−1. The scan at Q+1 accepts exactly those of
these translates also coprime to Q+1. Indeed, after Q−1, every earlier
eligible translate below Q has offset greater than Y. A collision between
two odd translates coprime to Q requires a gap of at least 2(Y+1).
This proves the paired assertion using the Erdos460.Greedy model and the
gap argument of FirstWindow.lean and research/SecondWindow.lean.

At Q = primorial Y, through 2Y the common accepted indices are precisely
1 and the primes in (Y,2Y], truncated at d < Q. For 2Y < Q this forces
weight at least 1 + sum 1/p and 3/2 + sum 1/(p+1), respectively, with
the same primes in both sums. These bounds do not grow without limit.

## Primorial multiples and arbitrary residue classes

Fix d > 0, r, W and a real C. There are P > 0, H and u such that every
multiple X of P above H gives Q = X−u congruent to r modulo d. On every
endpoint in [Q,Q+W], a single set R lies in the rough set and another
single set T lies in the selected proper part. Each weight exceeds C at
each endpoint, so the full weight exceeds 2C. The sets may depend on X.

Use ShiftDefect.window twice. Put s = r + 2d. Choose a left center M
divisible through a depth D ≥ d large enough for radius s+W. Put
t = (s+W+1) D! and X = M+t. Choose X divisible through a second depth
large enough for radius t and at least D. Subtraction preserves the
required divisibility at M. The entire block starting at Q = M+s lies
strictly between the punctures. Its proper witnesses come from M and
its rough witnesses from X. For d = primorial Y, r = 0 and W = 1 this
forces simultaneous large weights at arbitrarily late primorial multiples
and their successors. The multiplier need not be one.

Replay with `lake build ShiftDefect Saturation` and
`lake env lean -DwarningAsError=true CenterPair.lean`. The independent
finite scan is `python3 research/check_center_pair.py`.

## How far a change can travel

Write age for Q+1−m and R for any lower bound on the ages of old
selections that share a factor with Q+1. One may take R = 2(Y+1).
A newly selected m below Q requires a lost blocker b > m. Unless
b was lost directly, b in turn needs a new blocker above it.
The chain terminates because translates increase strictly below Q.
Every conflict costs at least 2(Y+1) in age. Thus new selections
start at age R+2(Y+1) or later, and indirect losses start at age
R+4(Y+1) or later. The inequalities include equality.

For Q equal to the primorial and 1 ≤ t with 4^t ≤ Y+1, each direct
loss consumes a distinct prime of Q+1 above Y. Their product is at
most Q+1 ≤ 4^Y. There are at most Y/t losses, each costing at most
1/(2Y) in the old weights, even over the full scan.

For any subset S of the old selections of age strictly below 6(Y+1),
successor_mass gives

    weight Q S + 1/(Q+1) ≤ weight (Q+1) B + 1/(2t).

The unit term Q in B pays for the denominator change by telescoping
over the full range of offsets. The error tends to zero with maximal t.
A bounded successor therefore forces a bounded old prefix. This still
leaves the tail beyond the cutoff and the growth of the old mass open.
At Q = 116, indirect loss really occurs. The old translate 11 at
offset 105 is coprime to 117 but loses to the newly selected 77.

## Alternating changes without a window cutoff

Write U for the new selections below Q and L for old selections lost.
For a blocker b missing in the opposite scan, discard all its primes
already used by the opposite anchor or by an earlier opposite selection.
At least one prime is discarded. Put d = Q−b. Each remaining prime p
can pay for at most one child because the children are pairwise coprime.
Its price is 1/(d+2p) for even Q and 1/(d+p) otherwise. Sum these prices
to obtain capacity. This calculation only looks at the prefix above b.

The two bounds in both_charges hold at every Q. The old weight of
indirect losses is at most the capacity of U. The old weight of U
is at most the reverse capacity of L. Each child chooses one conflict.
The injection into blocker-prime pairs handles ties and different
chain depths at once.

For Q the primorial through Y ≥ 2 and 1 ≤ t with 4^t ≤ Y+1, global_transfer
bounds the full old weight plus 1/(Q+1) by the successor weight plus
1/(2t) and the sum over U of positive parts of capacity minus 1/d.
Only translates with at least three distinct primes contribute.
At Q = 7902 the new translate 7843 = 11·23·31 blocks both 7781 and
7799. Their weights total 1/121 + 1/103 > 1/59. This refutes paying
for every individual family with its parent's weight at general Q.

The separate long_jumps bound is uniform. Collect every old selection
with any new blocker at offset d satisfying d² ≤ the old offset.
Together these losses cost at most 1/t. There are at most Y/t children
per blocker by the prime product bound. The d are distinct and exceed Y,
so summing 1/d² costs at most 1/Y. This estimate does not assume the
successor is bounded. A remaining loss must have every new blocker at
offset strictly above the square root of its own offset. Controlling
branching in that range and proving growth at general endpoints remain open.

## Simultaneous weighted peeling

For any anchored scan, the selected translates m with some prime
p dividing m and p² ≤ Q−m cost at most one in total. Such primes
are distinct by pairwise coprimality. When all primes through Y divide
Q the cost is at most 1/Y. Thus deep_iff reduces FullDiverges true
at every endpoint to just those selections where every prime factor
lies strictly above the square root of the offset.

At Q equal to the primorial through Y, discard the direct losses, the
small-factor terms and all long jumps. For each integer K ≥ 1, peel
any new blocker b whose remaining children weigh at most K/(Q−b),
removing those children too. Include equality. Each blocker pays once
and no removed blocker can touch a final child. Overlap is allowed.

The theorem simultaneous supplies a single R of remaining losses with

    W_Q(A) ≤ K W_{Q+1}(B) + 1/(2t) + 1/t + 1/Y + W_Q(R)

for Y ≥ 2, t ≥ 1 and 4^t ≤ Y+1. Every blocker touching R sees more
than K children in R itself, and at least K+2 distinct prime divisors.
The children consume different primes of b. Each such prime p satisfies
p² > Q−b. Hence (Q−b)^(K+1) ≤ b² ≤ Q². Every incident child has
offset a < (Q−b)², so residual_power confines R to a^(K+1) ≤ Q^4.
The power_tail theorem removes W_Q(R) entirely for the complementary
strict tail. This is a family of fixed-K estimates. Letting K grow
increases the coefficient on the successor weight. Uniform control
of the remaining prefix and growth at unrestricted endpoints remain open.

## One budget for every scale and both directions

Write H(r) = 1 + ∑ 1/p over primes p < r not dividing Q.
The fee of p is 1/H(p) − 1/H(p+1). Across every selected
translate at the same endpoint, the sum of all its prime fees
is at most 1 − 1/H(Q), since the prime supports are disjoint.
Discard selections whose fees cover their weight, including equality.
The remaining set has divergent weight exactly when the full scan does
(tight_iff). Every retained m and every prime p dividing it satisfy

    Q−m < p H(p) H(p+1).

The aggregate fee test is stronger than checking this separately at
each prime. The theorem tight_simultaneous imposes it before peeling
with an additive cost below one and no increase in the coefficient K.

For even Q, change_labels assigns distinct available primes to the union
of losses and gains below Q. At an assigned prime the child is the
smallest carrier in the two scans. Pairwise coprimality within each scan
prevents reuse, including across opposite orientations. The parent can
also be Q+1 for a direct loss. At age a = Q+1−m, parity forces 2p ≤ a.

Thus the total 1/a weight of both kinds of changes through age 2X+1
is at most (H(X+1)−1)/2. Over the entire scan the total of 2/(a H(a)²)
is at most 1−1/H(Q+1). These estimates apply to nonprimorial even Q too.
They do not supply a uniform bound on the unweighted variation as H grows,
or prove divergence of the retained mass at every endpoint.
