# Fixed slot differences and the remaining weighted cover

## Evidence and scope

The six declarations in `ShiftedOwnerProfile.lean` compiled locally with
Lean 4.36.0, warnings treated as errors, and only
`propext`, `Classical.choice`, and `Quot.sound` in their transitive axiom
reports (the arithmetic control uses only `propext`).
The entire five-module dependency chain was freshly compiled. Remote
exact-head CI is a separate gate.

The unchanged donor `OwnerProfile.lean` comes from
[PR 184](https://github.com/Svyable/erdos-460/pull/184),
commit `90310ba5d7c5933b4a55b19ce65422b48b4917cb`,
blob `38f63461ac707eb973dab39fa567548afcaed694`.
It was recompiled in this replay. Its earlier verification status is not
being used as a substitute for checking this dependency.

These are unconditional finite consequences of the actual acquisition
ledger. They do not prove that every weighted owner cover fails.
The analytic supply and sieve estimates from
[PR 170](https://github.com/Svyable/erdos-460/pull/170) remain written inputs.

## Certified fixed-difference theorem

Fix one endpoint n, an actual selected owner b, distinct target primes
p<r, and assume b<tau(p). For a list of distinct prime labels q owned
at b, choose actual cofactor slots j_q,k_q, strictly below n/p,n/r,
with q dividing both floor(n/p)-j_q and floor(n/r)-k_q.

Suppose all these slot pairs have the same difference delta:
j_q-k_q=delta. Then

    product(q) < p*r*(abs(delta)+1) + b*(r-p).

If every label is at least B, the left side can be replaced by
B^(number of labels). The formal statement uses nonnegative u,v with
j_q+v=k_q+u, and max(u,v) in the bound. Taking
u=max(delta,0), v=max(-delta,0) gives the displayed formula.

No ordering of the two cofactors is assumed. Both directed natural
quotient gaps are used, so a negative gap cannot be silently truncated
to zero. The proof does not require q to be distinct from p or r as an
extra hypothesis: ownership and target lateness already exclude the
problematic equality for p.

### Mechanism

Write D=floor(n/p)-floor(n/r). Each label divides n-b and D-delta.
Distinctness makes their product Q a common divisor. The integer

    E_delta = p*(n mod r) - r*(n mod p)
              + b*(r-p) - p*r*delta

is divisible by Q. If it vanished, reducing modulo p would imply
p divides n-b, contradicting the actual selected owner's lateness.
Hence Q<=abs(E_delta), while the two remainder bounds give the strict
envelope above.

This extends the equal-slot result of PR 184 to every fixed slot
difference. Mathematical priority outside the checked repository has
not been established.

## Falsifier that requires the shift term

At the complete strict anchored endpoint n=465:

    b=28, p=13, r=17, tau(p)=296, tau(r)=176,
    q=19: (j,k)=(16,8),
    q=23: (j,k)=(12,4).

Both labels belong to owner 28, both are greater than the 17-slot
window, and all four hits are strictly after the owner and strictly
before the target-prime acquisition. The shared difference is 8.

    Q=19*23=437 > 333=p*r+b*(r-p),
    abs(E_8)=1748 < 2101=p*r*9+b*(r-p).

Thus dropping the shift correction fails even within a coherent class.
The checker also includes a negative difference at n=401, the
late-target boundary at n=43, repeated-label rejection, an endpoint
perturbation, and strict anchored semantics. It checks complete
histories by independent gcd and prime-factor algorithms; it does not
infer an unbounded bounded-cost sequence from these finite endpoints.

## Limits that must remain visible

Partitioning all shared labels by their 2J-1 possible differences yields
a valid but often weak bound. In a dyadic target block the per-class
envelope is at most 6J*P^2, so multiplying the class bounds gives an
envelope of roughly (6J*P^2)^(2J-1). This is only a written consequence,
not a separate certified logarithmic theorem.

For comparison, at ONE target p, all distinct assigned labels divide
positive chronological gaps d(p,j)-b. Consequently their product
divides the product of those gaps, giving at most (2JP)^J.
This elementary single-target envelope is stronger than the aggregate
shift-class envelope. We therefore make no improved aggregate
height-budget claim from multiplying the new inequalities.

Moreover an assignment has at most J labels per target. A bound on
each difference class need not restrict the total overlap: the labels
can spread among different differences. A new weighted argument must
control this distribution or the reuse of a single label across many
target primes. The fixed-difference theorem alone does neither.

## Exact remaining wall

On the SAME endpoints with bounded FULL strict cost W(n), one still
needs a legal blocker assignment whose total excess above the chosen
owner capacities is o(log n), or another pointwise contradiction to
the written Omega(log n) demand. All legal owners must be retained
when forming a cut. Density-one supply, one-owner injections, and
bounded-prefix histories do not establish this implication.

The far-owner reductions in PRs 176, 177, 180, and 181 overlap. In
particular PR 180 improves the earlier polynomial ratio threshold.
This file does not claim that the old far-owner threshold is new.
The new finite result here is the fixed-difference determinant
extension and its necessary correction.
