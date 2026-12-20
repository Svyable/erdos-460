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
