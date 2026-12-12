# Expensive-only owner incidence retirement

Pin #170 at deb2c3e28072df1039362bb48830a32bca002c7f. WRITTEN consequence of its **written** analytic estimates, not a new sieve or a proof of bounded-subsequence exclusion. Finite Lean candidate; no local compiler.

Keep its actual G(n,P), X=log n, Z=X^A, J=floor(log^2 X), u=log P, H=2JP, R=floor(X^(1/4)), B(P)=exp(kappa*u^3/X^2). Weight w=(u log Z)/(Jp); actual legal label q has q!=p, q|c, Z<q<p/R, 0<b=tau(q)<d. Same endpoint throughout. W is the full strict anchored selected reciprocal sum. D=sum w >> X is the written §6 supply.

**Per-label normalized incidence** I_P(q) (sum of w of incident rows): (2) of #170 gives <<1/q for q<=B(P). For q>B(P), distinct later offsets d<=H in b mod q number at most H/q; at most K=ceil(X/u) distinct target primes per d since their product divides n-d. Each row weight <=u log Z/(JP). Thus I_P(q)<=2u log Z K/q << X log Z/q. Co-owners and row reuse are allowed. At an actual owner b, distinct prime labels q>Z divide n-b, so their number is at most K_Z=X/log Z.

## Proposition: cheap-edge retirement on bounded full-cost endpoints

L=sqrt(log X), T_s=K_Z L, T_l=X log Z K_Z L=X^2 L. Mark a legal edge cheap when q<=B(P), q>=T_s b, or q>B(P), q>=T_l b. At each owner in each target block the sum of normalized cheap label incidences is <<1/(Lb), by the preceding per-label bounds and K_Z. Sum over O(X) blocks: total cheap incidence << X W/L. Any row with at least one cheap edge is counted at least once; collapsing labels to owners only afterwards never undercounts this row union.

Hence on W<=C endpoints the mass of rows with even one cheap legal edge is o(X). Residual mass >> X has EVERY legal label expensive. This is assignment-independent and uses the whole tail cost, not density or primorial-only reasoning.

## Further retirement of high, near-scale small-modulus labels

Fix 0<delta<1/2. Suppose q>=exp(8X^(7/8)), q<=B(P), q<T_s b, b<=X^delta q. Then b>=q/T_s and b<<n^(1/3), and Pminus(n-b)<=q<=F b (F=ceil(X^5)). All such owners lie in complete high dyadic owner bands (V,2V] in #170 §4's scope (use P=V); the band is contained in [V/(RF),2JV]. Its written bound (3) gives reciprocal selected weight << X^2(log X)^2/(log V)^4. Sum over bands in log-scale from 4X^(7/8): S_high << X^(-5/8)(log X)^2. At most O(X^(1/8)) labels q>=exp(8X^(7/8)) divide n-b. And 1/q<=X^delta/b. Thus in every target block their total normalized small-modulus incidence is << X^(delta-1/2)(log X)^2. Across O(X) blocks it is o(X). Retire rows with any such edge too, rather than choosing an assignment.

Remaining Omega(X) demand on W<=C can use only:
1. small modulus q<exp(8X^(7/8));
2. high small modulus but b>X^delta q (delayed-scale);
3. middle/large modulus B(P)<q<p/R, q<T_l b.

The loss X log Z in the elementary large-modulus envelope cannot be dropped.

## Exact fractional cut dual (written)

Collapse all actual legal labels to distinct owners after retirement. For any owner subset U let F(U) be rows whose every legal owner belongs to U. Tariff c_b=X/(Lb). Minimum unmatched demand among fractional legal transports is max_U [sum_{r in F(U)} w_r - sum_{b in U} c_b], including empty U. Source->row w_r; row->legal owner D+1; owner->sink c_b. A minimum cut cannot sever a legal edge because cutting all source edges costs D. For given source-side U, include every row in F(U). Apply max-flow/min-cut. Thus an o(X) fractional deficit suffices for the contradiction, without integral rounding. On hypothetical bounded W the all-owner cut is already large: merely stating this dual is not progress on the arithmetic cut bound. The Lean candidate proves the necessary inequality for integer-scaled legal flows, not max-flow/min-cut.

## Exact wall

Prove the three residual classes cannot jointly support Omega(X) normalized demand on a common bounded-full-W endpoint sequence. The high small-modulus class invites an actual backward predecessor cover from tau(q) (rather than the already-falsified prime-reciprocal tariff). The low and large-modulus classes remain open; no density substitution. No claim of full #460, historical priority or external action.

CI: dedicated pinned Mathlib, four named standard-axiom reports required. No local Lean verification.
