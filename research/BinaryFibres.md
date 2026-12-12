# Binary-wheel tail bridges: smooth retirement and blocker matchings

Status: **finite Lean proof**, **written analytic narrowing**. No resolution
of full strict anchored Erdős 460, no novelty priority or external
submission claim. Stacked on exact PR #153 head
061e42b0cf8019a36e973ef94949f006808c7ed9. Its dedicated PR CI run
48945463433 succeeded. The new file uses only the actual
AcquisitionFixedPoint and BinaryWheel kernels, not any analytic hypothesis.
See BinaryWheel.md for the original sparse-batch construction.

Repository comparison: #105 is a short rough-candidate interval bound;
#185 is the complete weighted owner cut; #190/#202 constrain target-slot
cofactors and owner quotients; #110 localizes the far tail at fixed powers
of n. The new coordinates are instead prime factors of the OFFSETS a and
a-1, never factors of the translated mark n-a. Search for "large-prime
coordinates" and "cofactor matching" did not locate this exact theorem.
This is a repository-level comparison, not exhaustive literature novelty.

## 1. Finite theorem: local cofactor gap on either offset side

Use the exact strict anchored Greedy n S of AcquisitionFixedPoint. Put
W(n,D) = every prime <= D divides n or n-1, D >= 2. A row a is eligible
when 1<a<n and gcd(n-a,n)=gcd(n-a,n-1)=1. All selected a>1 are eligible.

Choose s=0 or s=1, a prime p>D, and two eligible offsets b<a with

    a=s+p*u, b=s+p*v.

If a prime q divides both n-a and n-b, then

    q>D, q != p, 2q | (u-v), 2q <= u-v.                 (G)

Proof: q>D by the wheel and eligibility. If q=p, p divides a-s and
n-a, hence n-s, contradicting eligibility against initial owner s.
Since q divides a-b=p(u-v), primality and q!=p give q|(u-v).
Both translated marks are odd (one initial owner owns 2); hence the
offset gap is even. Since p is odd, the cofactor gap is even. Since q
is odd, 2q divides the strictly positive gap.

**Local independence:** a fixed p and cofactor interval of diameter
less than 2(D+1) contains no pair of eligible rows with colliding
translated marks. This applies at arbitrary endpoint height, not only
a<=D^2. The rows need not themselves be selected. In particular, within
each such slab a given blocker prime can hit at most one eligible row.

## 2. Finite theorem: a simple bipartite graph of the square band

Use the strict cutoff a<(D+1)^2. On each side a-s, either it is
D-smooth, or it has a unique prime p>D and equals p*u with 1<=u<=D.
The small factors of u belong to the complementary initial owner
(the owner 1-s), by eligibility.

On rows with large factors on BOTH sides, assign the edge (p,r),
p|a, r|(a-1), p,r>D. There are no parallel edges: if two distinct
offsets have the same two factors, p*r divides their difference,
but p*r >= (D+1)^2 is larger than the whole band. The factors p,r
cannot coincide, since they divide consecutive integers.

For every rejected eligible row there is a genuine earlier selected
owner b>1 and a prime q>D dividing n-a and n-b. That q is different
from both p and r. By (G), two different rows blocked by the same
q cannot share either p or r, because both cofactors on that side
are <=D. Thus each q colour class is a MATCHING, not a general cover.
The actual owner of q is unique by the AcquisitionFixedPoint theorem.
Neither an injection from all rejected rows into all primes nor an
injection from all rejected rows into selected owners is asserted.

**Owner-local capacity:** fix an actual selected owner b, either side s,
and a prime p>D on that side. For any finite list of distinct eligible
square-band offsets all lying in that fibre, with legal blocker labels
q_i owned at b, the q_i are distinct. Therefore

    product_i q_i | (n-b);
    (D+1)^(number of rows) <= product_i q_i <= n-b.      (H)

This yields an endpoint-specific degree cap
floor(log(n-b)/log(D+1)) for each colour-owner subgraph.
The named Lean theorem slab_owner_capacity now gives exactly the same
product and degree tariff at ARBITRARY offset heights, on each fixed
cofactor slab [L,L+2(D+1)). Same-label injectivity is kernel-checked
there. At full height parallel two-coordinate edges are allowed only
at gaps divisible by p*r (parallel_edge_gap). Unlike a total-owner-count bound,
the cap survives arbitrary sharing of one owner across different
coordinates. It is a new cut constraint to impose alongside the
complete-neighborhood cuts of #185. It is not a proof that any
matching satisfying the arithmetic constraints is greedy realizable.

### Falsifiers and boundaries

- n=38,D=2, s=0,p=3,q=5, b=3,a=33. Actual owner 3
  selected, 33 eligible but rejected. Cofactors 1 and 11 have
  difference exactly 10=2q. The coefficient 2 in the witness-specific
  cofactor gap is sharp; a cutoff of 2q cannot be made inclusive. A full arithmetic replay searched n<38 as well.
- n=385,D=11: actual owner 24 (mark 361=19^2) blocks 62 and 138
  by the same prime 19. Edges (31,61) and (23,137) are disjoint.
  This refutes global single-use of a label; it respects matching.
- n=6861,D=10: actual owner 10 blocks 44 and 88 in the p=11
  fibre using different labels 17 and 13. Owner's mark 6851 is
  divisible by 17*13. This refutes single-use of an owner per fibre
  without refuting (H). All three fixtures are kernel checked.

## 3. Arbitrary-height canonical split (Lean)

For every positive integer m and cutoff D, there exist unique positive
u,v with m=u*v, all primes dividing u <=D and all primes dividing
v >D. The proof is by strong induction using the existing elementary
prime factor theorem, then cancellation using disjoint prime support.
It includes prime powers and the unit, with no factorization oracle.

For actual selected a>1 this split of m=a-s additionally forces every
prime of u to divide n-(1-s), by the binary wheel. This theorem is
not restricted to the square band or to the specific CRT lift.

## 4. Written new bridge: retire pure-smooth and bad small cofactors

This section uses PR #153's written construction, not an imported
Lean-certified analytic result. Fix its epsilon>0, E_k, Q_k, P_k,
M_k, delta_k, eta_k, t_k=c/k, and D_k=max P_k. Strengthen only the
lower cutoff for new primes in the terminating AP search so that
D_k>max(M_k^k, 2^k, M_k, previous cutoff); M_k>=2 can be required.
This does not affect any proof or harmonic batch target from #153.
Keep the exact minimal lift n_k=B_k+r_k, B_k=product_{p<=D_k}p.

For a finite prime set E write H(E)=product_{p in E}(1-1/p)^(-1).
PR #153's elementary Euler product estimates give
H(E_{k-1})<=2 k^(1/4) and sum_{p in Q_k union P_k}1/p
<= c/k+2^(-k-4). The sum over old-smooth m>M_k is
<=epsilon*2^(-k)/(4t_k).

Call an E_k-smooth positive u "bad" if it has a new prime factor
from Q_k union P_k, or if u>M_k. All bad harmonic mass is bounded by

    Bbad_k <= H(E_{k-1}) (H(Q_k union P_k)-1)
            + sum_{u>M_k, u old-smooth} 1/u
           = O_epsilon(k^(-3/4)).                      (B)

The first term counts every u with a new factor (including powers).
The remaining old-only tail is bounded by construction. To see the
rate, expand the new Euler product and use H(new)<=1/(1-s_k) for
s_k=sum_{p new}1/p<1. Then H(old)*(H(new)-1)
<=2 k^(1/4)*s_k/(1-s_k)=O(k^(-3/4)), and the old tail is
O_epsilon(k*2^(-k)).

**Unconditional written retirement at all horizons, pure-smooth case.**
For any selected offset a>D_k, if it has no prime factor >D_k, then
the canonical split from section 3 has v=1 and u=a, all factors in E_k.
Since a>D_k>M_k, u is bad. Thus the *entire* pure-smooth contribution
through n_k-1 is O_epsilon(k^(-3/4)). No cutoff or density substitution.

**Growing-horizon bad-cofactor retirement.** Set A_k=D_k^r_k for
integer r_k>=1. Every selected D_k<a<=min(A_k,n_k-1) has the canonical
split a=u*v with u E_k-smooth, v D_k-rough. By summing over all pairs
(u,v), not just selected rows, the total weight with u bad is <=

    Bbad_k * product_{D_k<p<=A_k} (1-1/p)^(-1)
      << Bbad_k * log(A_k)/log(D_k)
      = O_epsilon(r_k*k^(-3/4)).                       (T)

The sole additional analytic donor here is the classical Mertens
product estimate, uniform by taking a ratio of the two full products.
There is no independence of u,v or of endpoints, and overcounting
only increases this nonnegative upper bound. In particular take
r_k=max(1,floor(sqrt(k))); the discarded mass is O_epsilon(k^(-1/4)).
The retained rows in this growing polynomial window have
u<=M_k<D_k^(1/k), all u-primes OLD, and v>1 with every prime>D_k.

The exact n_k remains the same in every term. By the primorial height
bound log n_k=theta(D_k)+O(1) and the classical prime number theorem
(or Chebyshev lower bound), A_k<n_k eventually, since D_k>2^k.
The new window is still much shorter than the stretched-exponential
cutoff of #95; there is no assertion of control over its entire
selected weight, nor of any bound beyond A_k. (T) retires bad
cofactors, not all intermediate rows. The full tail outside the pure
smooth class remains open.

The infinite construction, bound (B), Mertens ratio, and (T) are
written proofs only. Their exact combinatorial support and factorization
are Lean-certified; no analytic proof status is transferred.

## 5. Missing implications, ranked

A. **Small-cofactor large-prime bridge.** On the actual n_k in (T),
bound or lower-bound the retained weighted mass with
a=u*v, u<=M_k old-smooth, v>1 D_k-rough. For a<(D_k+1)^2, v
is a single prime. All actual rejection covers on double-large rows
must satisfy the matching/degree cuts above. A lower estimate for
eligible edges is not by itself a lower estimate for selected weight.

B. **Matching-to-weight bridge.** To use these cuts for lower bounds,
find same-endpoint row weights and coordinate subsets such that no
legal chronological owner colouring with the height tariffs can cover
their entire demand under bounded selected cost. Need both incidence
supply and a weighted cut deficiency. Neither is supplied by (H).

C. **Height-to-deep bridge.** Past A_k, bound the remaining actual
selected weight (negative route), or force it to diverge on all
binary-wheel lifts (family-specific positive obstruction). The cutoff
log n_k~D_k makes (T) too short to discharge the original #95/#110
residual. A proof restricted to this family cannot prove full #460
divergence.

## 6. Certification and reproduction

From repository root:

    bash research/binary-fibres/check.sh

Pinned Lean 4.36.0; compiles the two exact parent modules and the
new BinaryFibres.lean with warnings fatal. Audits all 35 named
declarations; accepts only propext, Classical.choice, Quot.sound.
Independent gcd scans and exact rational controls run in normal
and optimized Python. Fresh exact-head replay and CI results are
recorded separately. No full root Lake build, independent referee
review or external submission.
