# First-hit contraction and actual owner support

Status: certified finite supporting result, not a solution of full
pointwise divergence. Base 4f410df (main, merged shell capture PR #86).
Imports the actual AcquisitionFixedPoint ledger.

Let r_p = n mod p. For an even anchor n, assume p is prime,
r_p<n, gcd(n-r_p,n)=1, and r_p<tau(p). A genuine earlier
blocking prime q has

    0 < r_q <= tau(q),  tau(q)+2q <= r_p < p,
    q < p,              3 r_q < r_p.

The factor two in the stride follows from parity of eligible offsets:
both the rejected row and the positive owner are odd, and q is odd.
Divisibility of the gap by q therefore strengthens to 2q. Since
r_q<q and r_q<=tau(q), the factor-three contraction follows.

In a wheel containing every prime <=Y, every eligible first hit
r_p < 2(Y+1)+1 is consequently acquired at r_p.

For any nonanchor prime with r_p<n, recurse on the strictly smaller
prime while its first hit is eligible and delayed. The path ends
at a positive prompt acquisition or a prime whose first hit is
anchor-blocked. The latter alternative is essential to the proof:
eligibility is not inherited by descending residues. The checked
path of k steps satisfies 3^k r_root <= r_p. More importantly it
exhibits k distinct positive actual owner times, all below r_p,
belonging to costSupport n tau, not merely k different prime labels.
This follows because after a step from p to q, all deeper owner
times are below r_q <= tau(q).

The path relation records the contraction and deadline properties
of the construction; it does not itself encode the full incidence
of every edge. Its existence proof chooses genuine blockers via
the ledger. Different paths can share owner times and root labels.

## Remaining mathematical obligation

A bounded-weight contradiction now needs an independent global
capacity estimate on overlapping paths/root fibres, or a supply
estimate for first hits that actually yields disjoint owner support.
The single-path certificate cannot be summed over starting primes
without accounting for shared owners. In particular there is no
assertion of a positive fraction of prompt roots, no uniform
weighted branching bound, and no transfer from primorial divergence
to all inputs. The prior weighted-shadow and clipped-credit
obstructions remain in force. No bounded subsequence or divergent
certificate has been constructed.

Replay (Lean 4.36.0, core-only, from repo root):

    tmp=$(mktemp -d)
    cp research/AcquisitionFixedPoint.lean research/FirstHitContraction.lean "$tmp/"
    cd "$tmp"
    export LEAN_PATH="$tmp"
    lean +leanprover/lean4:v4.36.0 -DwarningAsError=true -o AcquisitionFixedPoint.olean AcquisitionFixedPoint.lean
    lean +leanprover/lean4:v4.36.0 -DwarningAsError=true -o FirstHitContraction.olean FirstHitContraction.lean
    leanchecker +leanprover/lean4:v4.36.0 -v FirstHitContraction

Both compiles and fresh-process kernel replay exited 0.
Seven audited declarations depend only on standard axioms, with
path_root axiom-free. No admissions, no full Lake build, no merge,
no independent referee review or external submission.
