# Pointwise two-sided scale gap for actual cofactor blockers

WRITTEN analytic deduction from the written inputs specified below,
COMPUTATIONAL finite exact controls, Lean arithmetic candidate.
Not a resolution, novelty claim, or Palomar submission.
Parent #108 ddf3e297704b641e64fc9b1d5ebd403a0ceec072.
Read-only inputs #95 UpperBand.md at
6d2092fe852ffd33aee3d72bb7a6f36e20c86c02 (its estimate (4));
#97 candidate transition at 5cdca730e9f1d04104b040d8ccf2a0539d477636;
#43 DelayObstruction.md at 82acd0e2fa29b1be0364152957af6201ddd0c2ab.
Those analytic inputs are written, not Lean-certified.
No proof status transferred from #128 (endpoint rank moments);
this pass concerns a single exact primorial at a time.

## 1. Statement: uniform within EVERY high dyadic prime block

Let n=P(Y), X=log n, D=floor(sqrt(n-1)), W=X^(7/8),
J=floor((log Y)^2). For every complete dyadic block (P,2P] with
P>=exp(4W), 2P<=n^(1/3), put u=log P.
Use the actual anchored strict greedy scan and positive owner b(q)
of q, undefined if not acquired through D. All candidate offsets
d(p,j)=n mod p+j*p, 0<=j<J, are strictly below D for large Y.
For every fixed A>=1, uniformly in these blocks, all but o(1/u)
reciprocal-prime mass consists of p with BOTH properties:

(i) p is not acquired by offset 2JP; no anchor-eligible candidate
of p in the J-slot window is blocked by a prime q>=p/X^(1/4).

(ii) At least c_A log Y different j in the window have
Pminus(floor(n/p)-j)>Y^A. Each such slot is rejected by the actual
greedy scan, with at least one earlier acquired prime q dividing
the cofactor and satisfying

               Y^A < q < p/X^(1/4).

Choosing one actual blocker per such slot gives DISTINCT q labels
for that p. Different q labels may share an owner. Across different
p their blockers may repeat. No aggregate injection is claimed.
The reciprocal mass of (P,2P] is asymptotic to log 2/u, so the
exception is negligible relatively in every block. This is not
density of endpoints, nor a lower bound on selected weight.

## 2. Localize the upper-band sieve (written)

Use R=X^(1/4) and F=ceil(X^5), and set H=2JP, L=P/(RF).
Consider any pairwise coprime selection of positive offsets with
L<=b<=H and Pminus(n-b)<=F b. Its weight S_loc satisfies

              S_loc << X^2 (log X)^2/u^4.                  (1)

All marks here are composite: n-b>n-sqrt(n)>F sqrt(n) for
large n, so a prime mark or unit cannot pass the displayed condition.
Each selected mark has a distinct least prime r. If b>=X^2 r,
the total cost is at most X^-2 sum_{r<=sqrt(n)}1/r
=O(log X/X^2), absorbed in (1) since u<=X/3.

Otherwise L/X^2<r<=F H, so the relevant dyadic r blocks have
log endpoints v=u+O(log X), and only O(log X) blocks occur
(the ratio F H/(L/X^2) is polynomial in X). We have v>=W and
r<=sqrt(n). Write b=n mod r+j*r, 0<=j<X^2. Its cofactor
floor(n/r)-j has no prime <=Z=exp(eta_0 v^3/X^2)<r.
Apply #95 estimate (4): in a dyadic block (B,2B], for fixed j
and fractional-part interval of length t>=1/(2F), the prime
count is O(t B/(v log Z)). Its parameters apply: W<=X^0.9,
log F=O(log X)<<W^3/X^2, v<=X/2, and both sieve levels fit.
This estimate comes from Suzuki Lemma 3 (integer exponential
sum) and two simultaneous upper sieves, not a lower sieve at
the parity barrier. See primary HTML
https://arxiv.org/html/1811.02556v2#S3 and the cited #95 proof.

For j>=1 take the entire fractional-part interval and use
1/b<=1/(jB). Sum 1/j=O(log X). For j=0 we have b/r>=1/F;
the dyadic fractional-part decomposition of #95 gives
O(log F) intervals of length >=1/(2F), with reciprocal weight
at most 1/(tB) on each. In total each r block costs
O((log X+log F)/(v log Z))=O(X^2 log X/u^4).
Summing just O(log X) blocks proves (1).
The localization is essential; using #95's GLOBAL upper sum
would not give a uniform exceptional proportion in every block.

## 3. Exact localized incidence and owner budgets

Let Q contain all primes q with P/R<=q<=H and actual positive
owner b(q)<=H. Write h(Q)=sum_{q in Q}1/q.
Every owner carries at most K=ceil(X/log(P/R)) such labels
because their distinct product divides n-b<n.
Every mark n-d likewise has at most K target prime factors
p in (P,2P]. K<<X/u.

Split Q at b(q)<q/F (far) versus b(q)>=q/F (near).
A far owner has b<H/F, so there are at most H/F possible positive
integer offsets, and each contributes at most K R/P in prime mass.
Hence h(Q_far)<=2 J R K/F.
For near labels L<=b<=H and Pminus(n-b)<=q<=F b, so the owner
appears in S_loc. Also 1/q <= (H/(P/R))/b=2JR/b.
Summing once per actual owner gives the exact bound

          h(Q) <= 2 J R K (1/F+S_loc).                     (2)

For each q in Q, later offsets d<=H blocked by q have
d=b(q)+kq, k>=1. There are at most H/q=2JP/q of them,
not H/q+1, since the positive predecessor is fixed.
For each such d, the number of target p is <=K and 1/p<=1/P.
Therefore the weighted incidence over all such (p,d,q) triples
is <=2JK h(Q). This includes every relevant candidate hit even
if multiple p share the same row, with no false injectivity.

Every p acquired by H belongs to Q. If an eligible candidate of p
is blocked by q>=p/R, then q<=d-b<=H and q>=P/R, so q belongs
to Q, and that p is counted in the incidence sum.
The reciprocal weight B_bad of their union is bounded by

 B_bad <= (1+2JK) h(Q) <= (1+2JK) 2JRK(1/F+S_loc).           (3)

This is deterministic for actual scans. It is stronger than
counting early proper owners alone: the tiny-offset root case is
paid by the far owner count, and the near-root case is paid by
the localized deep-factor sieve.

Insert J=O((log X)^2), R=X^(1/4), K<<X/u and (1) into (3):

 B_bad << X^(4+1/4)(log X)^6/u^6
            + X^(1/4-3)(log X)^4/u^2.

Since u>=4X^(7/8), after multiplying by u the first term is
O(X^(-1/8)(log X)^6)=o(1), and the second is o(1) as well.
This proves (i) outside o(1/u), uniformly in every block.

## 4. Exclude all fixed polynomially small blocker labels

For fixed A>=1, use Z0=Y^A, and for p in the block let
C_p count slots 0<=j<J with Pminus(floor(n/p)-j)>Z0.
These are anchor-eligible since p>Y, Z0>=Y and
n-d(p,j)=p(floor(n/p)-j). Unlike the anchor-only window,
this window deliberately excludes ALL potential cofactor
blockers <=Z0, even if unowned.

The written #97 moment argument extends from Y to Z0:
Suzuki Lemma 7 plus Erdos-Turan gives uniform quotient discrepancy
O(P Y^(-B)) per residue for moduli <=Y^C, for any fixed B,C.
Check the primary lemma (102)-(103) at the HTML above:
log P>=4X^(7/8) dominates its threshold, log Q comparable to X~Y,
P/Q exponentially small, and all frequencies and moduli polynomial.
Use the fundamental lemma of dimension one or two at sieve cutoff
Z0 and level Z0^s for arbitrary sufficiently large fixed s.
All moduli are still polynomial in Y for fixed A,s; choose B large
enough to absorb the at most d bad residue classes per modulus d,
the sum over moduli and the prime-block normalization N(P)~P/u.
For one slot the product density V0=prod_{ell<=Z0}(1-1/ell)
is asymptotic to e^(-gamma)/(A log Y), uniformly over the block.
For two slots with difference h, the product density is zero if h
is odd, and otherwise has normalized ratio
  2 C_Z0 prod_{ell>2,ell|h}(1+1/(ell-2)),
where C_Z0=prod_{2<ell<=Z0}(1-1/(ell-1)^2).
The dimension-two lower and upper sieve apply uniformly for even h
(the product is bounded below by a constant times V0^2).
Since J<=log^2Y<Z0, all prime factors of h<J are included.
The convergent divisor expansion in #97 gives average normalized
pair factor 1+o(1) over the ordered off-diagonal pairs.
Explicitly g(d)=prod_{ell|d}1/(ell-2) on odd squarefree d, and
sum_d g(d)/d=1/C_infinity. The triangular sum
(2/J^2) sum_{k>=1,2dk<J}(J-2dk) is <=1/(2d) and tends to 1/(2d);
dominated convergence gives the stated average.

Thus E C_p=(1+o(1)) J V0 and Var(C_p)=o((JV0)^2)+O(JV0).
Since JV0~e^(-gamma) log Y/A tends to infinity, Chebyshev gives
C_p>=JV0/2 for all but o(1) of the primes in the block, in ordinary
prime count at this SAME endpoint. Within the block, weights 1/p
differ by at most a factor two, so excluded reciprocal mass o(1/u).
Constants may depend on fixed A. No claim of a uniform growth rate
for A(Y) is needed or made.

Combine with (i). An eligible slot for unacquired p is rejected by
an actual earlier positive owner of q != p; that q divides the
cofactor, hence q>Z0. By (i), q<p/R. If q were reused for two slots
i<j of this same p, it would divide j-i<J<Z0<q, impossible.
This proves (ii). In particular the combined window forces
order log Y many distinct strictly smaller labels for almost all
high prime mass in EACH block, not just some prime at some scale.

## 5. Exact remaining analytic wall

The previous coarse E2 competition statement has now become a
two-sided, chronological, many-distinct-child descent:

  target p in (P,2P]; >=c_A log Y rough cofactor slots;
  every slot has an actual earlier q in (Y^A,p/X^(1/4));
  q labels distinct within each p.

The obstruction to solving #460 is aggregate reuse across DIFFERENT
p and sharing of earlier owners. Neither the per-p injectivity
nor the local high-q incidence bound controls the middle-range
blockers q<<p/X^(1/4) over many p scales. The crude incidence
bound gives only h(Q_mid)>>1/(X log Y) per block; summing those
lower bounds without disjointness is invalid. A mean or density
of endpoints is not relevant. To flip, find a weighted global
capacity bound for these middle-range actual chronological fibres
on exact primorials under M(Y)<=C, or a direct surviving-weight
lower bound independent of these fibres. No bounded sequence and
no divergence conclusion. This is not a proof of the full problem.

## 6. Replay / certification

python3 research/check_scale_descent.py
python3 -O research/check_scale_descent.py
lean -DwarningAsError=true research/BlockerScaleGapCore.lean

Both Python modes actually ran locally: 8397 exact block budgets,
166 distinct cofactor blocker slot checks, direct gcd against
factor scan, actual multi-target shared-hit control n=397,d=12,
and far/near equality boundary n=70. All rational arithmetic exact.
These are finite checks of (2)-(3) and slot injectivity, NOT tests
of the unreachable asymptotic high blocks. The core-only Lean
candidate proves finite scaled budget composition and distinct
slots, not the analytic inputs or the actual scan. Lean unavailable
locally; exact-head CI and independent analytic referee audit
required. No PURE label. No external submission.
