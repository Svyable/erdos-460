# Expensive-only owner incidence retirement

Pin #170 at deb2c3e28072df1039362bb48830a32bca002c7f. WRITTEN consequence of its **written** analytic estimates, not a new sieve or a proof of bounded-subsequence exclusion. Finite Lean candidates; exact-head CI is required. The actual-ledger real-weight bridge below has explicit hypotheses.

Keep its actual G(n,P), X=log n, Z=X^A, J=floor(log^2 X), u=log P, H=2JP, R=floor(X^(1/4)), B(P)=exp(kappa*u^3/X^2), with 0<kappa<=1 (decrease the absolute sieve constant if necessary). Weight w=(u log Z)/(Jp); actual legal label q has q!=p, q|c, Z<q<p/R, 0<b=tau(q)<d. Same endpoint throughout. W is the full strict anchored selected reciprocal sum. D=sum w >> X is the written §6 supply.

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

## Stronger scale-dependent retirement (written)

This sharpens the fixed-delta rule above, conditional on the SAME written
estimates (1) and (3) of #170 at deb2c3e28072df1039362bb48830a32bca002c7f.
It does not inherit kernel status from those notes. Put ell=log X and
Qstar=exp(8 X^(7/8)). After cheap-edge retirement every small-modulus
edge has q<T_s b, with T_s=X/(A sqrt(ell))<=X eventually.

For a positive actual owner define

    T(b)=(log b)^4 / (X^3 ell^4).

Further retire EVERY row having a legal edge with

    Qstar<=q<=B(P),     b/q<=T(b).                         (SD)

The total normalized loss is O_A(X/ell)=o(X), independently of W.

**Admissible owner bands.** Since q<T_s b and q>=Qstar, b>Qstar/X.
For its dyadic band (V,2V], v=log V is at least 4 X^(7/8) eventually.
Since b<n, T(b)<=X/ell^4<=X. With 0<kappa<=1 and u<=X/3, (SD)
implies b<=Xq<=X exp(kappa X/27)<=X n^(1/27). Therefore
2V<=2b<=n^(1/3) eventually. This last estimate, rather than b<H,
is what puts the owner band in #170's permitted range.

The actual incidence q|n-b gives Pminus(n-b)<=q<T_s b<=F b.
Also n-b>F b in this range. The band (V,2V] is inside
[V/(RF),2JV]. Thus the written localized estimate yields

    sum_{V<b<=2V, b selected, Pminus(n-b)<=Fb} 1/b
       <= C0 X^2 ell^2/v^4.                              (L)

**All co-owned labels are charged.** Fix a target block P and an owner
b in this band. Equation (SD) gives q>=b/X, hence log q>=v/2
eventually. Distinct qualifying primes at b have product dividing n-b,
so there are at most 2X/v. Moreover

    1/q <= T(b)/b <= 16 v^4/(X^3 ell^4 b).

The written normalized small-modulus estimate is I_P(q)<=C_A/q.
Consequently the sum of ALL qualifying label incidences at b is at most

    32 C_A v^3/(X^2 ell^4 b).

Sum over this owner band using (L): at most 32 C_A C0/(v ell^2).
The log band values v have spacing log 2 and range
4X^(7/8)<=v<=X, so their reciprocal sum is O(ell).
Thus a target block loses O_A(1/ell). There are O(X) target blocks,
giving O_A(X/ell). Any retired row is charged at least once in that
incidence sum; repeated labels or owners cannot invalidate this upper
bound. No assignment is chosen before retirement.

**Strict improvement.** For all relevant owners,
T(b)>=256 X^(1/2)/ell^4. It eventually exceeds X^delta for each fixed
delta<1/2. At scales log b comparable to X the threshold reaches
X/(log X)^4. The new rule therefore contains the previous fixed-delta
rule and controls a larger delayed-owner range.

The remaining high small-modulus class must now satisfy

    b/q > (log b)^4/(X^3 (log X)^4).                      (WALL-SD)

Low labels q<Qstar and the elementary large-modulus class remain.
This is a written strengthening of the reduction, not a proof that
the residual demand is small. The analytic inputs remain unformalized.

## Actual-ledger real-weight bridge

ActualOwnerRetirement.lean imports the exact AcquisitionFixedPoint ledger.
Its positiveSupport is proved equal to the canonical costSupport set:
anchor zero and sentinel n are excluded; the unit mark is included.
It uses the FULL real reciprocal sum on that set.

The finite theorem actual_cheap_retirement states: for nonnegative real
row weights, let rate(q) upper-bound each cheap label's row incidence.
Every label is an actual positive acquired prime at the SAME endpoint.
If for every actual positive selected owner b,

    sum_{q:tau(q)=b} rate(q) <= E/b,

then the mass of all rows having any cheap label is <=E*fullCost(n,tau).
The exact co-owner conservation identity retains every label without
assuming owner injectivity. actual_residual_mass then gives

    residual mass >= D-E*fullCost(n,tau).

All per-label and per-owner envelopes are explicit premises. The cheap relation
is arbitrary; this module attaches its acquired prime labels to actual owners,
not the full analytic G(n,P) row specification. It proves equality of the
finite supports; a literal coercion theorem equating the rational ledgerCost
to this real sum is not yet included. This finite
bridge neither asserts their analytic estimates nor proves the weighted
Hall cut bound. Arbitrary REAL weights are supported, so the logarithmic
normalization does not rely on an invalid rational common-denominator
argument. Nine new named declarations join the four integer core audits.

The independent checker compares a direct gcd greedy scan with a prime
ledger, then checks exact rational row mass with repeated row offsets,
co-owned labels, one global owner budget and strict chronology. It tests
the n=6 anchor perturbation, n=13 shared-label row, unit mark, empty
support and co-owner multiplicity controls. Non-elidable guards are used
in normal and optimized Python. Finite computation does not certify
the written asymptotics.

## Exact wall

Prove the three residual classes cannot jointly support Omega(X) normalized demand on a common bounded-full-W endpoint sequence. Its delayed-scale threshold is strengthened by (WALL-SD). The high small-modulus class invites an actual backward predecessor cover from tau(q) (rather than the already-falsified prime-reciprocal tariff). The low and large-modulus classes remain open; no density substitution. No claim of full #460, historical priority or external action.

CI: dedicated pinned Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474; thirteen named standard-axiom reports and normal/optimized replay required. Exact-head status is recorded separately. Local compiler unavailable for this extension.
