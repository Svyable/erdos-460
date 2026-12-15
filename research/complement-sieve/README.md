# Exact complement-sieve cuts for Erdős #460

Stacked on PR #205 (d0bc5b4e90a9015f3cab45eeda336490a7eaa192).
Finite Lean bridge only; neither divergence nor a bounded subsequence is proved.
The classical Hall mechanism is a donor, not a novelty claim. The new formulation
retains the actual chronological prime ledger and the exact high-band mask.

For any finite family of labeled rows i=(p,j), p prime, j<n/p, write
a=n%p+j*p and m=n/p-j. Legal labels q satisfy q prime, q != p, q|m,
Z<q, Rq<p, and 0<tau(q)<a. A single owner may own multiple labels, and
the same row offset may occur with different p,j. These are the literal
coordinates of PR #170's SeedRetirement.hit and cofactor and the Legal
predicate used by research/weighted-owner-reuse:research/OwnerCuts.lean.
The direct adapter is proved from definitions, not by importing an unmerged branch.

For an owner pool B and left grid endpoint L=(Z+1)*floor(a/(Z+1)), set
P_i(B)=product of q<=n prime with q!=p, Z<q, Rq<p,
0<tau(q)<L and tau(q) outside B. Then the complete legal neighborhood
of i is contained in B iff gcd(m,P_i(B))=1.

Why: any allowed blocker acquired in [L,a) divides a-tau(q), which is
positive and at most Z, contradicting q>Z. The complementary pool
product detects every outside edge and the target p is excluded.
Products are squarefree and split exactly at any acquisition cutoff.
The width restriction is essential; frozen_loss_iff describes exactly
which rows are lost if the prefix is frozen too early.

Consequently weighted trapped mass is the cofactor sieve sum
F(B)=sum_i w_i * 1_{gcd(m_i,P_i(B))=1}. For all labeled candidates,
the mass with nonempty neighborhoods trapped in B is F(B)-F(empty);
the additive identity is certified over any additive commutative monoid.
For nonnegative integer demand units, if every positive-demand row has
a legal neighbor, slotAllocation_iff_gridCuts gives equivalence of
complete split allocation with excess at most E and
F(B)<=sum_{b in B} capacity(b)+E for EVERY B.
One capacity per owner is retained globally across all windows.
The additive mass identity is generic, but the Hall allocation theorem
is in integer units, not a general real allocation theorem.

Actual fixture n=47: selected offsets
0,1,2,4,6,10,16,18,28,30,34,36,40,46.
For p=7,j=0, a=5, m=6, Z=2,R=1, tau(7)=40.
The complete unmasked positive owner set is {1,2}, but the masked
neighborhood is {2}: q=3 is legal, q=2 excluded. Freeze at L=1
incorrectly passes the row; the correct grid L=3 preserves the blocker.
Lean certifies actual greediness, acquisition times, strict mask
separation and the over-wide freeze counterexample.

## Missing analytic bridge

For the high-band row supply from the prior written reduction, put X=log n.
On every same-n sequence with bounded full S(n), establish a uniform
bound on the frozen cofactor sieve cuts:
F(B) <= X/sqrt(log X) * sum_{b in B} 1/b + o(X), for every actual owner pool B.
This is a sufficient target, not an estimate proved here. Under the written
linear supply the full pool alone already gives a contradiction if the
bound holds; the reformulation does not make that arithmetic automatic.
The advantage is a precise moving product sieve in cofactor coordinates,
with no independence assumption and no relaxation to arbitrary residue
representatives. A real/rational scaling adapter and the analytic supply
are not transferred from the donor. Need a bound on actual prefix
product distribution, or a counterexample to that proposed bound.
No global originality claim, no Palomar submission.

Reproduce: lake exe cache get; bash research/complement-sieve/check.sh.
Lean 4.36.0, pinned Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.

