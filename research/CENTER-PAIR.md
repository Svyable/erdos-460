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
