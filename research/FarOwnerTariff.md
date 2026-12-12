# Far-owner retirement on the same endpoint — Dec 12

Status: new written reduction, conditional on PR #170's written analytic
small-modulus estimate and high-block supply where used. The finite arithmetic
candidate is FarOwnerTariff.lean; exact-head CI required. No proof of full #460,
no density-one replacement, no certification inherited from the parent.
Parent: deb2c3e28072df1039362bb48830a32bca002c7f (PR #170).

## Exact new reduction

Use the same X=log n, Z=X^A, J, R, dyadic P, u=log P,
H=2JP, B(P)=exp(kappa*u^3/X^2), rows G(n,P), and strict
positive selected weight W(n) as the parent. A legal incidence is (P,p,j,q)
where q is an actual earlier positive blocker of that row, b=tau(q)>0.
Its normalized weight is u log Z/(J p). Count ALL legal incidences, not an
injection or a convenient assignment. Fix any endpoint n, including odd n.

Let Lq=log q and let T_s=X sqrt(log X),
T_m=X^(5/3) log Z sqrt(log X).
Retire a row if it has ANY legal edge of either class:
  small: q<=B(P) and q Lq >= T_s b;
  middle: q>B(P) and q Lq^(2/3) >= T_m b.
The removal mass is at most the total retired edge mass.

Claim:
  D_removed(n) << X W(n)/sqrt(log X),
with the small-modulus part conditional on parent estimate (1).
Thus on every bounded-cost sequence W(n)<=C, removed mass is o(X).
If the parent's written supply is correct, the surviving rows still have
normalized demand >> X on those SAME endpoints, and EVERY legal blocker of
every surviving row satisfies the reverse strict inequalities in its class.
No assertion that the residual excess is sublinear.

### Proof: small moduli

Summing parent (1) over j<J gives normalized incidence mass O(1/q)
per (P,q), even before the chronological suffix improvement.
There are O(X) target blocks. For each fixed positive owner b, the product
of its DISTINCT prime labels divides n-b; hence sum_{tau(q)=b} log q <= X.
For a retired small label, 1/q <= log q/(T_s b).
Sum over all owner fibers, each owner billed once in W, and over at most
O(X) blocks:
  removed_small << X^2 W/T_s = X W/sqrt(log X).
The shared-prime and shared-owner multiplicities have both been retained.

### Proof: middle moduli

For an actual earlier owner b, any later hit d is in b+q*N_positive.
There are at most floor((H-b)/q) such offsets through H, exactly the
translated progression in FarOwnerTariff.lean. A hit d has at most X/u
distinct target primes in (P,2P], since their product divides n-d>0;
each prime occurs in only one row at that d. Their row weights before
normalization are <=1/P each. Therefore normalized mass for (P,q) is
  <= (u log Z/J) ((H-b)/q) X/(u P) <= 2 X log Z/q.
This bound uses no sieve and no distribution of n.

For fixed q in the middle range q>B(P), u<(X^2 log q/kappa)^(1/3).
Dyadic spacing is log 2, so the number of eligible blocks is
O(X^(2/3) (log q)^(1/3)), irrespective of assignment.
Summing the last incidence bound over those blocks gives
  O(X^(5/3) log Z (log q)^(1/3)/q).
For a retired middle label, (log q)^(1/3)/q <= log q/(T_m b).
Use the SAME per-owner log-product budget and then sum over actual positive
owners. This gives
  removed_middle << X^(8/3) log Z W/T_m
                  = X W/sqrt(log X).
The proof permits q shared by many target primes and blocks and multiple
q at one b. It does not require q to be the least factor of n-b.

Uniform alternative, useful for the finite scaled cardinal tariff:
retire q>=X*b in the small range; then small mass is O(X W/log Z).
Retire q>=X^(5/4)(log X)^2*b in the middle range; for each P use
at most X/log B(P) labels per owner and the above elementary incidence
bound. Since sum_P 1/log B(P) << X^(1/4) (dyadic sum of X^2/u^3
starting at 4 X^(7/8)), total middle mass is O_A(X W/log X).
Both variants remove only rows with an actual retired edge.

## EXACT WALL

The remaining row-owner cover is confined to q log q < T_s b for small
moduli and q(log q)^(2/3) < T_m b for middle moduli. This is a
same-endpoint narrowing of #170's gate, NOT a proof of divergence.
In particular q much smaller than its owner b is still legal. One must
bound the residual weighted mass or its tariff excess by o(X) along
bounded-cost endpoints. Reusing the normal-order statement is invalid.
Neither the parent's sieve nor a near-owner retirement is kernel-certified
by this file. Historical novelty not claimed; this refines the pinned #170
normalized row-incidence gate (as opposed to prime reciprocal excess).

## Finite controls and scope

Lean candidate: translated progression (no artificial hit at b), actual
costSupport membership, exact scaled owner tariff retaining K labels per
owner, residual arithmetic. The integer tariff theorem assumes per-label
upper mass and owner fiber capacity; log thresholds and asymptotics above
are written mathematics, not Lean conclusions.

n=19 is an actual shared-owner control: b=1 owns q=2 and q=3;
rows (d,p,q)=(4,5,3),(5,7,2),(9,5,2) are delayed target rows.
Dropping the owner fiber count is not valid: at n=7,b=1 owns 2,3,
and abstract admissible label caps m_2=1/2,m_3=1/3,T=2 give
T*(m_2+m_3)=5/3>1/b despite each label satisfying q*m_q<=1.
The latter is a capacity-model falsifier, not a conjecture counterexample.
Regression uses exact rational masses of actual ledger incidences, not
the asymptotic high-block normalization. Python normal and optimized
local runs: 506 endpoints, 60760 progressions, 26630 incidences,
2024 tariff checks, 530 shared-fiber controls. Exact-head Lean pending;
no local Lean installation in this session. No external submission.
