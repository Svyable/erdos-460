# Residual-hyperbola bridge for the actual high-reuse core

Status: unconditional written finite theorem and Lean candidate. No
full Erdős #460 resolution; the analytic supply and the weighted Hall
estimate remain written/open. Source pin: main
845af1dce4134112504e8f0458cb1a33a0131ea5; AcquisitionFixedPoint.lean
blob 8f72fe48981c6466fd41659726ad9fea33f56ea1. Lean 4.36.0.

## Why this bridge, not another owner-capacity scalar

Read-only comparison: #201/#206 give heavy prime-label multiplicity,
#207/#208 preserve complete neighborhoods under peeling, #197 gives
exact owner-quotient row adjacency, #202 transfers roughness into a
short interval at the actual owner's quotient, #205 supplies the exact
weighted Hall cut. None of those read PR descriptions gives the
inverse-height bound in terms of the residual AFTER BOTH the delayed
target and blocker have been removed. This is a new proposed bridge
relative to those inspected descriptions, not a literature priority claim.

Fix one endpoint n, actual acquisition times tau, one prime label q
with positive owner b=tau(q), and legal rows at distinct pending target
primes p. Write
    n = p*q*t+d,  b<d<tau(p),  0<d<Jp,  t>=1.
Here t is Z-rough because the original cofactor c=q*t is Z-rough.
The same q may serve many targets and several q may share b.

### Bridge A: exact two-sided carrier
For positive p,q,t, an arithmetic d exists with b<d<Jp and the
factorization iff
    floor(n/(q*t+J)) < p <= floor((n-b-1)/(q*t)).
The strict upper owner boundary matters. An actual graph edge ALSO
requires d<tau(p), primality, the actual positive owner, and roughness.
The interval alone does not manufacture legal edges.

### Bridge B: inversion excludes a height range
Suppose p<r, with residuals t,s at hits d,e. If t<=s, multiply
n=pqt+d by r, n=rqs+e by p, and subtract:
    (r-p)n <= r*d - p*e < J*p*r.
Consequently J*p*r <= (r-p)*n forces t>s. In particular
J*r^2<=n is sufficient. The exact gap criterion also permits a
larger range for well-separated targets.
For equal residual t=s, the independent restriction
    (r-p)*q*t = d-e < J*p
holds even outside the height range. If J<=q, each distinct target
has at most one hit in this label's J-slot window (the slots differ
by multiples of q in the cofactor).

### Bridge C: rough residual inventory forces an inverse heavy-label cap
Let K>=2 distinct legal targets lie in [P,U] with J*U^2<=n.
Order them increasingly; their residuals decrease strictly.
Since each residual is either 1 or >Z, the largest residual is at
least Z+K-1. The first row gives
    P*q*(Z+K-1)+b < n.
This is an inverse cap on q in the heavy-label core, preserving the
actual endpoint and actual owner. In particular if
    n <= P*q*(Z+1)+b,
every residual is 1 and the core has at most one target for that q.

The certificate applies to every actual subfamily of the complete
legal neighborhoods, including any residual core of #207/#208. To
use it for a global deletion one must check the height range, distinct
targets, and the exact scale of P,q,J,Z,K. Near P~sqrt(n/J) and Z>>K
the new cap can beat the raw progression estimate; at much smaller P
it may be weaker. Do not replace the existing estimate unconditionally.

For wider target blocks, retain the exact two-sided carrier interval
for each residual t. The corresponding capacity is bounded by the
sum over allowable rough t of the number of prime p in its carrier
interval, intersected with the original target band. The interval
and height results are formalized separately; the sum/count and
any analytic estimates of it are WRITTEN, not certified.
 
## Falsifier and positive control

At n=40, J=3, Z=2, q=3, owner 1, targets 7 and 11 acquire at 33 and
29. The legal hits d=19 and e=7 both have residual 1. Thus a claim
of unconditional strict residual descent is false, even on actual
complete greedy histories. The gap-height inequality is satisfied.

At n=199, J=2, Z=2, q=3, owner 1, targets 5 and 7 have actual legal
hits d=4 and e=10, with residuals 13 and 9. The square-height
condition holds and the strict descent follows. The Python replay
computes all histories independently by literal gcd. The Lean
fixtures are explicitly numerical, not certificates of the actual
acquisition values at these two endpoints. General actual-ledger
adapter and rejection are separate declarations.

## EXACT WALL

The bridge retires large labels in the small-height regime only.
It does not control the total mass of low-q, large-residual fibres
or the overlapping high-height carrier intervals. On the SAME
bounded-full-cost endpoints, still need the weighted Hall deficit
bound o(log n) for the complete residual core, or construct a genuine
bounded full S(n) sequence. The finite inequality is unconditional;
the asymptotic application is not.

## Repro

bash research/residual-hyperbola/check.sh
The gate compiles the exact acquisition source and both candidate modules,
checks 28 named standard-only axiom reports and runs the independent
replay in normal and optimized Python. No build/CI success claimed
until observed on the exact head. No merge, Palomar or upstream.

See [COMPRESSION.md](COMPRESSION.md) for the two-tier wide-height packing extension.
