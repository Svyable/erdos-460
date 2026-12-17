# Two-tier residue compression: the wide-height bridge

This extends ResidualHyperbola.lean, retaining the actual Row interface.
It is a written theorem with a Lean candidate until the exact-head
build succeeds. It does not replace the actual legal graph with its
arithmetic superset.

Fix n, q, b=tau(q), J, Z and K distinct sorted legal targets p in
[P,U]. Write t=(n-d)/(pq) and put
    T=floor((n-b-1)/(Pq)).
All residuals satisfy t<=T, and each is 1 or >Z.

Let H1,H2 be positive integers. For i=1,2 let B1=1, B2=Z+1.
Assume, independently for each i, either
    J U^2 <= H_i n
or
    J U <= H_i q B_i.
A valid explicit choice is the smaller of the two ceiling ratios:
    H_i = min(ceil(J U^2/n), ceil(J U/(q B_i)))
for positive J,n,U,q. No actual graph approximation is hidden.

**Theorem:**
    K <= H1 + H2 max(T-Z,0).

Proof. Encode each actual target into a compact integer key:
    t=1:   p mod H1;
    t> Z:  H1 + H2*(t-(Z+1)) + (p mod H2).
The ranges are disjoint. Equality of two keys within a tier forces
both equal residual and equal residues modulo H_i. If p<r, the
positive difference r-p is at least H_i. But the residual inversion
inequality gives (r-p)n<Jpr<=JU^2, contrary to the height alternative.
The direct equal-residual inequality also gives
    (r-p)q t < Jp <= JU,
contrary to the spacing alternative because t>=B_i. Hence the key is
injective and lies in [0,H1+H2 max(T-Z,0)). Count the keys.

This gives an exact finite degree cap **above and below** J U^2=n,
unlike the simpler descending-list bound. It separates the unit
semiprime tier from the nonunit rough tier. The nonunit tariff H2 can
be significantly smaller than H1 due to Z+1; both are also bounded
by the height ratio. If n<=Pq(Z+1)+b, all residuals are 1 and K<=H1,
so any core with minimum degree >H1 cannot contain this label.
This is useful at the same endpoint with no independence assumption.

The uniform analytic Hall step is still missing. In particular the
count may be much larger than actual degree for small q and large T.
The sharper per-residual tariff
    sum_{t=1 or t>Z, t<=T}
        min(ceil(J U^2/n), ceil(J U/(q t)))
is a written refinement (sum one injective residue inventory for each
t), not claimed formalized by the two-tier theorem. A uniform weighted
estimate of those capacities against the full actual owner cost is
the next bridge. Distinct labels at a common owner still share one
owner budget. No asymptotic claim, no priority claim.
