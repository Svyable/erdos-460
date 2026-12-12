# Rough owner progressions and a polylogarithmic middle-label reduction

**WRITTEN, conditional analytic reduction.** No analytic theorem in this
note is Lean-certified. The finite determinant theorem in the adjacent
file has its own certification and does not certify this note. All sums
are at the SAME endpoint n, with the actual strict anchored acquisition
ledger and FULL positive selected cost W(n).

## Inputs and donor boundaries

Use the definitions and written good-row supply of
[PR 170](https://github.com/Svyable/erdos-460/pull/170),
pinned at deb2c3e28072df1039362bb48830a32bca002c7f,
including equation (3) and the localized upper-sieve input used in its
Section 4. Set X=log n, Z=X^A for fixed A>=1,
J=floor((log X)^2), R=floor(X^(1/4)), F=ceil(X^5), and H=2JP.

The uniform interval upper sieve below is classical. The same
rough-quotient method appears in
[PR 25](https://github.com/Svyable/erdos-460/pull/25),
research/NormalizedCollisionBudget.md at
1c9d0da0bd112c964f06abe48faa704bacf9bd86
(blob ac0c9e0464a81c094d91baa6532d0385d5c81a75).
Here it is transported to PR 170's actual rows, multiplicities, and
normalization. This is not a new sieve or a certified analytic import.

## 1. Recover roughness in the elementary owner-row cap

Let q be an actual admissible positive blocker of a good row in
(P,2P], and b=tau(q). Put m=(n-b)/q, an integer. Every blocked hit has

    d=b+t*q, t>=1, and (n-d)/q=m-t.

Since n-d=p*c(p,j), p>Z and c(p,j) is Z-rough, m-t is Z-rough.
There are at most T=floor(H/q) possible positive t. The admissible
condition q<p/R and p<=2P gives T>=J*R. Thus T grows at least as fast
as X^(1/4) times a squared logarithm. All hits obey d<n; for large n,
H<sqrt(n), so extending to this t-interval does not introduce a
nonpositive quotient.

Take z=min(Z,T^(1/10)). A dimension-one Selberg upper bound gives

    #{1<=t<=T : m-t is z-rough} << T/log z + z^2,

uniformly in the shift m. Expand the square majorant: each divisibility
condition has T/e+O(1) solutions, the main quadratic form is O(1/log z),
and the absolute error is O(z^2). Since T>=J*R, log z >>_A log Z and
the error is absorbed. Thus distinct hit offsets number

    <<_A H/(q log Z).

At one offset, at most X/u distinct target primes lie in the block,
where u=log P, since their product divides n-d<n. A target p and hit d
determine j uniquely. The original normalization therefore gives

    I_P(q)=(u log Z/J)*sum_{good rows having blocker q} 1/p
           <<_A X/q.                                      (R)

This recovers a logarithm from the elementary 2X log Z/q bound. It does
not give the small-modulus 1/q estimate. All legal incidences, including
repeated labels and multiple target primes on one hit, remain counted.

## 2. Restrict to a power-scale target band

Fix 0<epsilon<1/4 and retain complete dyadic blocks with

    epsilon X <= u <= X/4.

For sufficiently large n these are in PR 170's range, with
Theta_epsilon(X) blocks and written normalized supply >> X.

Write B(P)=exp(kappa*u^3/X^2), eta=kappa*epsilon^3.
Every middle-modulus q>B(P) satisfies q>n^eta. An actual owner has at
most 1/eta such distinct labels, since their product divides n-b<n.

Let 1<=L<=F. We bound every incidence with q>B(P) and q>=L*b,
splitting at q>=F*b.

## 3. A global selected-owner weight estimate

Intermediate labels L*b<=q<F*b have owners satisfying

    n^eta/F < b <= 2J*n^(1/4),
    least_prime(n-b) <= q < F*b.

Let S be the reciprocal selected weight in that range with
least_prime(n-b)<=F*b. A conservative use of PR 170 equation (3),
summed over dyadic owner bands, gives

    S <<_eta (log X)^2/X.                                  (S1)

Each band lies inside the parent's localized interval, its logarithmic
size v lies between eta X/2 and X/4+O(log X), and
sum v^(-4) <<_eta X^(-3). All marks here are composite since n-b>F*b.

One can save the overlapping-owner-band logarithm by applying the
parent Section 4 least-prime argument once globally. For each selected
owner let r=least_prime(n-b). These r are distinct across owners.

* If b>=X^2*r, its total cost is at most
  X^(-2)*sum_{r<=n, prime}1/r = O(log X/X^2).
* Otherwise n^eta/(F X^2)<r<=2FJ*n^(1/4). These primes occupy O(X)
  dyadic r blocks, with v=log r bounded below by eta X/2 and above by
  X/4+O(log X). Write b=n mod r+j*r, where 0<=j<X^2.
  The mark's least prime is r, so its quotient is rough to the
  parent's cutoff exp(c*v^3/X^2), which is smaller than r.
  For j>=1, the parent's written two-coordinate upper sieve and
  weight 1/(j*r) cost O(X^2 log X/v^4) per r block after summing j.
  For j=0, r<=F*b forces frac(n/r)>=1/F. Splitting this fraction into
  O(log F)=O(log X) dyadic intervals and using the same sieve gives
  the identical bound. Its required interval length is at least 1/(2F).

Summing over r blocks, with no repeated owner-band decomposition, yields

    S <<_eta log X/X.                                     (S2)

This is a WRITTEN reuse of the same upper-sieve input, not a consequence
of equation (3) by algebra alone. Both the scope check and this stronger
form must receive analytic review. Equation (S1) remains an explicit
fallback if only the parent's displayed estimate is admitted.

## 4. Price the middle labels globally

For far labels q>=F*b, the distinct-prime product cap gives

    sum_far_q 1/q <= W(n)/(eta F).

For intermediate labels L*b<=q<F*b, using one global owner inventory,

    sum_intermediate_q 1/q <= S/(eta L).

Repeated use across target blocks does not create additional owner
primes. Sum (R) over O(X) target blocks and use (S2):

    total_middle_incidence(q>=L*b)
      <<_{A,epsilon,kappa} X^2 W(n)/F + X log X/L.          (M)

With only (S1), the second term is X(log X)^2/L instead.

Choose L=(log X)^2. On any unbounded sequence of the SAME endpoints
with full W(n)<=C, (M) is

    O_{A,epsilon,kappa,C}(X/log X + X^(-3)) = o(X).

Delete every row touching at least one such legal middle blocker.
Union mass is bounded by total incidence. Under the written supply
premise, Omega(X) demand remains, and EVERY legal middle blocker of
each surviving row satisfies

    tau(q) > q/(log log n)^2.

The fallback from (S1) gives the analogous cubic-log threshold.
The target restriction retains enough demand; there is no density
averaging or bounded-prefix substitution.

## 5. Evidence boundary and exact wall

The elementary quotient identity and finite ledger reasoning are exact.
The interval upper sieve, selected-weight upper sieve, and target
supply remain analytic written inputs. No standard-axiom audit of an
adjacent finite theorem is evidence for these estimates.

This transports the older rough-quotient method to PR 170's normalized
middle-label problem and avoids repeated owner-band costs. Compared
with the checked PRs 176, 180 and 181, it replaces a polynomial-in-X
middle ratio by a polylogarithmic one in a sufficient power-scale band.
PR 177 treats a high SMALL-modulus owner regime; its scope is distinct.

The remaining middle labels have owners b>q/(log X)^2, and the
small-modulus labels remain. The fixed-difference determinant restricts
coherent shared-label classes but does not bound the total weighted
load over all classes and targets. Breaking that cover on the same
bounded-FULL-cost endpoints is still open. No resolution, mathematical
priority, merge, or external submission is asserted.
