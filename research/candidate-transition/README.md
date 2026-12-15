# Exact-primorial anchor-candidate transition

Status: written analytic theorem using published exponential-sum and
fundamental-lemma inputs, plus Lean-checked finite greedy bridge. Not
a resolution of full Erdős 460. No external submission, issue or merge.

Base: 46910277a0b728fe4cb9514f2d5c0410821d0831 (PR72, stacked on PR59).
Live main observed c01b29cc932ae8f8bd125f2d5920e0679a4d461d.
Read-only: PR43 now 82acd0e2fa29b1be0364152957af6201ddd0c2ab,
research/DelayObstruction.md, supersedes the small-excess target;
PR44 4f6aea1b7b177bd998f472df5226fff229e75773 remains a covariance
model, not pointwise. PR79 audits the written delay obstruction;
PR84-87 and 90 explore clipped credit and shell assembly; PR92 gives
causal cofactor depletion. No old branch is changed.

## 1. Retire the false target; isolate a sharper question

For exact primorial n=P(Y), D=floor(sqrt(n-1)), the middle mass M(Y)
is the sum of 1/a over selected Y<a<=D. As in PR43, a bounded
subsequence would refute full divergence; primorial divergence alone
would not prove the all-n statement. The newer PR43 written theorem
has E(T)>=c log Y for every legal assigned-prime cover and T<=b log Y.
Its proof uses a one-slot upper sieve for floor(n/p)-j. The old
sufficient small-excess target is therefore retired, subject to the
written analytic proof. The finite transfer does not reverse.

Question: at what scale does the anchor cease to prevent acquisition
of a prime p, before the chronological nonanchor blockers are applied?
This is necessary supply, not actual acquisition.

Let V=product_{ell<=Y prime}(1-1/ell), so V~e^{-gamma}/log Y.
Use complete dyadic blocks (P,2P] in the range

    2^ceil(Y^(3/4)) <= P,    2P <= n^(1/3).

Denote their union by I_Y (start at the first permitted power of two).
Mertens and Chebyshev imply sum_{p in I_Y} 1/p asymptotic to
(1/4) log Y. The small upper cutoff ensures all candidate offsets
below Jp, 1<=J<=floor((log Y)^2), lie strictly below sqrt(n)
for sufficiently large Y. They are >0; selected offsets <=Y other
than 1 do not occur. Define

    r_p = n mod p, m_p = floor(n/p),
    a_{p,j} = r_p+jp,  0<=j<J,
    Z_p(J) = #{j : gcd(m_p-j,n)=1}.

Since p>Y does not divide n, 0<r_p<p and
n-a_{p,j}=p(m_p-j). Anchor eligibility is equivalent to the
cofactor gcd condition. The finite identity and equivalence are
Lean-checked, not just an approximation.

## 2. Written theorem: first two moments and transition

Uniformly over the complete blocks above and 1<=J<=log^2 Y,
let N=#primes in (P,2P] and E be the uniform mean over these primes.
Then, as Y->infinity,

    E Z_p(J) = (1+o(1)) J V,
    E[Z_p(J)^2] = (1+o(1)) J V + O(J^2 V^2).

If also J->infinity the second term is asymptotic:
    E[Z_p(J)^2] = (1+o(1)) J V + (1+o(1)) J^2 V^2.

Consequently:
- uniformly, the fraction with Z>0 is comparable to min(1,J V);
- for J=o(log Y), that fraction is (1+o(1)) J V;
- for J/log Y->infinity (within the stated upper bound), the
  fraction with Z=0 is o(1), uniformly by the second moment.

Summing using 1/(2P)<=1/p<=1/P, the reciprocal mass of primes in
I_Y with an anchor-eligible hit is comparable to min(J,log Y).
For J/log Y->infinity, the missing reciprocal mass is o(log Y).
This proves a genuine transition at J of order log Y at one fixed
primorial endpoint. It does not prove early GREEDY acquisition.

### 2a. Discrepancy at every fixed polynomial modulus

For any fixed B,A>0, uniformly in 1<=d<=Y^B and residue t,

    #{P<p<=2P : floor(n/p)=t mod d} = N/d + O_{A,B}(P Y^(-A)).

Use the half-open interval for frac(n/(dp)) of length 1/d,
Erdos-Turan with H=ceil(Y^(A+3)), and Suzuki Lemma 7 with
Q=hn/d, 1<=h<=H. The actual primary HTML statement was checked:
https://arxiv.org/html/1811.02556v2#S3 (Lemma 7, (102)-(103)).
It gives
    sum_{P<p<=2P} e(Q/p) <<
    (P(log Q)^(-A')+P^(3/2)Q^(-1/2))(log Q)^5
for arbitrarily fixed A', once P>=exp(B(A')(log Q)^(2/3)
(loglog Q)^(1/3)). Here log Q asymptotic to log n, comparable
to Y, the lower bound P>=2^ceil(Y^(3/4)) meets the threshold
for sufficiently large Y, and P/Q is exponentially small
because 2P<=n^(1/3), d<=Y^B. Choose A' sufficiently large
to absorb the log factors and harmonic sum. This argument
generalizes the fixed Y^2 modulus bound of DelayObstruction.md.
No averaging over n is used.

### 2b. Lower and upper sieve for one and two slots

Apply the dimension-one and dimension-two fundamental lemma with
level Y^B (fixed B sufficiently large for any prescribed relative
error), using the floor quotient as the sifted multiset. Standard
weight-level statement: Friedlander-Iwaniec, Opera de Cribro,
Lemma 6.11; also Tao, 254A Notes 4, fundamental lemma:
https://terrytao.wordpress.com/2015/01/21/254a-notes-4-some-sieve-theory/
and Ford, Sieve Methods, Thm 3.6:
https://ford126.web.illinois.edu/sieve2023.pdf#page=38 .

One slot excludes one class per prime ell<=Y, so its product
density is V. For distinct slots i,j with h=|i-j|, exclude
nu_ell=1 if ell|h and 2 otherwise. When h is odd, ell=2
excludes both residues and the intersection is exactly empty.
For even h all nu_ell<ell, and the density is
    V_2(h)=product_{ell<=Y}(1-nu_ell/ell).
The dimension condition holds uniformly in h: beyond the finitely
many small primes each factor is at least 1-2/ell, and comparison
with (1-1/ell)^2 has a convergent product error, independent of h.

For squarefree d<=Y^B, CRT gives prod nu_ell<=2^omega(d)<=d
residue classes. The preceding discrepancy yields remainder
O(d P Y^(-A)); total error for bounded sieve weights is
O(P Y^(2B-A)). Choose A>2B+10. By PNT, N comparable to P/log P
and log P=O(Y); this error is o(N V^2), uniformly. For even h
the local product V_2(h) is bounded below by a fixed positive
multiple of V^2 (see product below), so relative errors vanish.
The fundamental lemma relative error can be made arbitrarily
small by first fixing B large and then taking Y large. Hence
each single-slot fraction is (1+o(1))V and each even-gap joint
fraction is (1+o(1))V_2(h), uniformly in i,j,J. This uses two
sieve dimensions, not independence of the slots.

### 2c. Mean of the exact pair factors

Put C_Y=prod_{2<ell<=Y}(1-1/(ell-1)^2), converging to C_*>0.
For h even,
    V_2(h)/V^2 = 2 C_Y prod_{2<ell<=Y,ell|h}(1+1/(ell-2));
for h odd the ratio is zero. For large Y, J<=log^2 Y<Y,
so all prime factors of 0<h<J lie in the product.
Let g(d)=prod_{ell|d} 1/(ell-2) for odd squarefree d,
and zero otherwise (g(1)=1). The product expands as sum_{d|h}g(d).
The positive sum
    sum_d g(d)/d = prod_{ell>2}(1+1/(ell(ell-2))) = 1/C_*
converges.

Thus the ordered off-diagonal normalized pair sum equals
    (2/J^2) sum_{h=1}^{J-1}(J-h) V_2(h)/V^2
  = 2 C_Y sum_d g(d) (2/J^2) sum_{k>=1,2dk<J}(J-2dk).

For each fixed d, the parenthetical factor tends to 1/(2d)
as J->infinity (a Riemann sum for the decreasing triangle).
It is <=1/(2d) for every J by upper integration of that triangle.
The convergent positive dominating series gives limit
2 C_* sum_d g(d)/(2d)=1, and a uniform bound for every J.
This proves the asserted second moments, with diagonal J V.
No Gallagher higher-moment theorem or Poisson assumption is needed.

### 2d. Convert moments to actual candidate supply

For integer Z>=0, Pr(Z>0)<=E Z and Cauchy gives
Pr(Z>0)>=(E Z)^2/E Z^2. These prove comparability. For J V->0,
Bonferroni 1_{Z>0}>=Z-Z(Z-1)/2 gives the sharper equivalence.
For J V->infinity, Var(Z)/(E Z)^2=o(1)+O(1/(JV)); Chebyshev
bounds Pr(Z=0). The limits are uniform in the block. Each
block has harmonic mass between N/(2P) and N/P. Mertens gives
total mass ~(1/4)log Y since log of the two log endpoints
differ by (1-3/4)log Y+O(1). The same comparisons transfer the
stated order bounds and the missing-mass bound. No selected
offset mass follows without greedy causality.

## 3. Certified bridge and remaining obstruction

At any eligible candidate hit, either p is actually acquired by
that offset, or some earlier selected owner c has a prime
q>Y, q!=p, dividing the cofactor m_p-j. The latter follows
from actual greedy rejection, then divisibility by p*cofactor
and coprimality of distinct primes. There is no assumed
unique blocker. In a window with index diameter <=Y, any such
chosen cofactor witnesses for different eligible indices are
distinct: a shared q>Y divides their nonzero index difference.
If p is unacquired by the last hit, the whole eligible window
requires at least Z_p(J) distinct previously acquired nonanchor
prime labels. Lean proves the exact list cardinality statement
unacquired_window_budget for any containing pool of such labels.

The implication "anchor eligible -> selected" is false even on
an exact primorial. At n=P(19)=9699690, p=79, r=70,
j=1 gives eligible offset 149 but prime 59 at selected offset 31
blocks it. The actual owner of 79 is 307 (independent scan).
The finite rejection and owner 31 are kernel-checked without
assuming membership; the later acquisition is replayed.
For large J/log Y, the written moment theorem says most primes
have many eligible hits, so actual acquisition delay beyond that
window cannot be explained by the anchor alone. This is a new
supply gate, not a bound on the set of delayed acquired primes.

The exact next obligation is an aggregate *weighted* actual
cofactor-blocker budget across p in I_Y for J much larger than
log Y, or a direct lower bound on accepted mass from those
candidate windows. Local injectivity is not global injectivity
(PR54, PR92); many p can reuse q at different offsets. In addition
early acquisition at tariff of order log Y by itself gives at
best a constant after dividing gross prime mass by that tariff.
The sublogarithmic capped-credit route cannot be rescued just by
using anchor eligibility in the high range I_Y: PR43's upper
bound/obstruction remains. Must exploit weight in additional
ranges or a new actual-owner mechanism. No candidate sequence
with bounded middle weight, and no full positive or negative
resolution.

## 4. Verification

Core-only Lean 4.36.0, exact PR59 Delay.lean rebuilt. Six audited
declarations: hit_identity, eligible_iff, candidate_dichotomy,
quotient_blockers_distinct, unacquired_window_budget,
eligible_not_accepted_fixture. No admissions; only the standard
axioms, fixture axiom-free. Initial strict elaboration failed on
Decidable of an opaque eligibility predicate; unfolded it and
replayed. No Mathlib Greedy transport or full Lake build.
The published analytic inputs and new moment theorem are written
proof, not Lean-checked or independently refereed.

Python normal and -O exact replay: 42 wheel windows, 5362 actual
prime-window incidences on exact primorials through Y=23,
1971 positive candidate windows, 592 positive windows with p
not acquired by their horizon, 625 eligible hits in those windows.
Explicit checks for exact CRT pair formula, first/second moments,
Cauchy, Bonferroni, eligibility, strict cutoff, chronological
cofactor blockers and distinctness. Direct gcd scanner through
Y=19; independent prime-event scan through 23. These small
primorials do not reach the asymptotic I_Y range. Finite replay
does not verify the discrepancy theorem or asymptotics.

    tmp=$(mktemp -d)
    lean +leanprover/lean4:v4.36.0 -DwarningAsError=true -o "$tmp/Delay.olean" research/middle-delay/Delay.lean
    LEAN_PATH="$tmp" lean +leanprover/lean4:v4.36.0 -DwarningAsError=true research/candidate-transition/CandidateTransition.lean
    python3 research/candidate-transition/replay.py
    python3 -O research/candidate-transition/replay.py

No novelty or priority claim; no external submission.
