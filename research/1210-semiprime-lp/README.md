# Erdős #1210: elementary semiprime rounding

Research date: 2026-12-12.

## Scope and status

The main new formal target in this branch is a pointwise rounding theorem for **squarefree semiprimes**. It starts from the original prime-divisibility capacities and returns a subset whose members are pairwise coprime in the ordinary arithmetic sense. Its proof composes the arithmetic short-window lemma with finite owner-class rounding.

The written proof below is unconditional. Source compilation and axiom certification are separate: use the exact commit's "Semiprime LP finite core" CI run and its named declaration audit. A previous successful arithmetic-core run does not certify the added owner and apex declarations.

This does not solve unrestricted Erdős #1210 or #460. Mathematical priority has not been established. All new proof code is original and covered by the repository MIT license.

## Exact finite theorem

Let n be a natural number and S a finite family of integers m<n, each equipped with a factorization

    m = p_m q_m, with p_m < q_m both prime.

Let x_m>=0 satisfy the genuine prime capacities

    sum_{m in S: ell divides m} x_m <= 1   for every prime ell.

For every D with D^2<=n, there is a pairwise coprime T subset S such that

    sum_{m in S} x_m/(n-m)
      <= sum_{m in T} 1/(n-m) + |{p_m : m in S}|/(D+1).

With r=floor(sqrt(n)), this gives

    sum_{m in S} x_m/(n-m)
      <= sum_{m in T} 1/(n-m) + pi(r)/(r+1).

The Lean statement spells out pi(r) as the cardinality of the finite set
of primes in {0,...,r}; it does not hide a convention about prime counting.

The finite theorem is pointwise in every feasible x. It assumes neither
a fractional optimizer nor any matching-polytope result. Taking maxima
in the finite optimization problems yields

    0 <= F_n(S)-I_n(S) <= pi(r)/(r+1).

The standard prime-density estimate makes the last bound O(1/log n).
That asymptotic deduction and the optimization-maxima corollary are
written consequences, not separately audited Lean declarations here.

## Backwards proof: charge the tail, then select the head

Set w_m=1/(n-m). Divide S into short items n-m<=D and long items n-m>D.
Designate the smaller prime p_m as the item's owner.

### 1. The larger factor is a private leaf

If two distinct integers u,v in [n-D,n) share a positive divisor ell,
then ell divides their positive difference and therefore ell<D.

For a short semiprime m=pq, p<q, the larger factor satisfies q>=D:
otherwise both p,q<=D-1, so

    n-D <= pq <= (D-1)^2,

inconsistent with D^2<=n. It follows that q cannot divide any other
integer in the short window.

Two short semiprimes with distinct smaller-prime owners are therefore
coprime. Any common prime would either be a repeated larger factor,
already ruled out, or their equal smaller factor.

This is the arithmetic bridge. It is not inferred from a graph analogy.

### 2. Choose one best item per owner

In each nonempty short owner class choose an item with the largest weight.
The owner-capacity constraint and nonnegative fractional masses give

    sum_{m in the class} w_m x_m
      <= max(w_m) sum_{m in the class} x_m
      <= max(w_m).

Summing produces an owner-injective set T dominating the short fractional
objective. The arithmetic bridge makes this actual T pairwise coprime.

OwnerRounding.lean also proves a reusable signed-weight tail bound with
nonnegative owner tariffs; the selected-head theorem uses nonnegative weights.

### 3. Pay for the long tail once per owner

Every long item's weight is at most 1/(D+1). Charge its fractional mass
to its smaller prime. Each owner has capacity at most one, so the total
long objective is at most

    number of owners / (D+1).

Since p_m^2<=p_m q_m=m<n, every owner is at most floor(sqrt(n)).
This finishes the finite error bound.

## Certified interfaces to inspect

- FiniteCore.lean: repeated_factor_lt_width;
  square_window_product_no_two_small_factors; no_double_repeated_factors;
  short_larger_factor_large; short_larger_factor_unique;
  different_short_owners_coprime.
- OwnerRounding.lean: owner_class_rounding; owner_tail_budget;
  owner_tail_uniform.
- SemiprimeApex.lean: reciprocalWeight_nonneg;
  prime_feasible_implies_owner_capacity;
  semiprime_fractional_rounding_owner_capacity;
  semiprime_fractional_rounding;
  semiprime_owner_image_subset_small_primes;
  semiprime_fractional_rounding_sqrt.

The two capacity formulations are connected by a proved lemma.
The semiprime apex concludes ordinary Set.Pairwise Nat.Coprime,
not merely injectivity of an auxiliary owner map.

## Falsifiers and boundary controls

1. **Zero gap is false.** For n=30, S={6,10,15},
   F=19/240, I=1/15, and F-I=1/80.
   A fractional half on each item and an exact prime-price dual certify F.

2. **The window restriction matters.** For n=16,D=10,
   {6,10,15} is an allowed triangle; D^2<=n fails.

3. **The owner orientation matters.** For n=39,D=6, the short semiprimes
   34=2*17 and 38=2*19 have distinct larger primes but gcd=2.
   Choosing by the larger prime would not certify coprimality.

4. **Arbitrary prime powers break short-window integrality.**
   At n=202,D=13, all of

       189=3^3*7, 192=2^6*3, 196=2^2*7^2

   lie in [189,202), and D^2<=n. Every pair has gcd>1.
   The half-valued fractional packing has value 67/390.
   The integral optimum is 1/6=65/390, so the gap is 1/195.
   The prime prices

       y_2=37/390, y_3=1/195, y_7=14/195

   sum to 67/390 and cover every item's weight exactly.
   Thus the claimed fractional optimum is also certified from above.
   This falsifies extension of the short-window exact rounding mechanism;
   it does not disprove a vanishing global rounding gap for the larger class.

check.py retains the arithmetic regression n=2..1000.
check_rounding.py uses exact rational arithmetic for 1,490 pointwise
rounding cases through n=250, including sparse families, empty cases,
zero width, square-root width, original prime capacities, genuine gcds,
and both dual-certified fractional gaps. Finite tests check the encoding;
they do not replace the universal Lean proof.

## Stronger earlier written bound: separate proof status

The earlier written argument gives the better constant

    F-I <= pi(sqrt(n))/(4 sqrt(n))

for families consisting of squarefree semiprimes and prime powers,
with the unit handled separately. It uses classical fractional-matching
half-integrality. Its graph-to-polytope and odd-cycle-rounding bridges
have not been formalized in this branch. The weaker elementary theorem
above is the target of the new complete Lean chain.

## Rounding proof

Compress singleton prime-power supports to their largest reciprocal weight; use a private leaf at the prime to encode each singleton. Semiprimes give unique edges between distinct primes. The packing constraints are precisely the degree constraints of fractional matching. Use the classical half-integrality of extreme points of the degree-constrained fractional matching polytope (integral matching edges and vertex-disjoint half-valued odd cycles). No blossom inequalities are included in F_n.

For each half-valued odd cycle, D is the maximum offset of its edges, all of which are squarefree semiprimes (private leaves cannot lie on a cycle). The arithmetic lemma forces D > sqrt(n). Remove an edge of minimum weight 1/D. The residual even-edge path splits into two alternating matchings; the larger weight is at least half of the residual total. The loss from rounding the cycle is at most 1/(2D) < 1/(2 sqrt(n)).

Every edge has a prime at most sqrt(n), since its product is < n. Every odd cycle thus contains at least two such primes (they cover all edges of a cycle of length at least three). Vertex disjointness gives at most pi(sqrt(n))/2 cycles. Round independently, retain integral edges and singleton units. Summing losses gives the claimed bound. The standard estimate pi(x)=O(x/log x) is only needed for the final asymptotic.


## Duplicate checks, licenses, and the exact wall

Primary context:
- https://www.erdosproblems.com/1210
- https://arxiv.org/abs/2606.17955
- https://erdosproblemaday.com/report/1210

Radical compression and singleton baseline reductions appear in the
working report. Matching half-integrality is a classical donor.
Neither is claimed as a new theorem. The candidate contribution is the
uniform arithmetic rounding bound and its pointwise elementary proof.
Targeted searching has not identified an exact duplicate, but historical
and registry clearance remains incomplete.

THEOREM: pointwise semiprime rounding with owner-count error;
the square-root specialization has loss pi(floor(sqrt(n)))/(floor(sqrt(n))+1).

FALSIFIER: n=202,D=13,{189,192,196} defeats arbitrary edge-dependent
prime-power extension, with certified gap 1/195.

EXACT WALL: higher prime powers lose the private-larger-factor property;
larger prime supports lose the two-factor model entirely. Extending the
bound requires a proved replacement for that arithmetic bridge. Even a
zero integrality gap would not supply an upper bound for the unrestricted
fractional optimum. No clone to #460 inherits a theorem status.

## Reproduction

Use the parent repository's pinned Lean 4.36.0 and mathlib revision
fc4f59e577feb1a4956671bc04ac18aaaf8cd842. The dedicated workflow compiles
FiniteCore, OwnerRounding, and SemiprimeApex in order, treats warnings as
errors, audits all 15 named declarations, rejects admissions and custom
axioms, and executes both exact Python checkers.

Only standard Lean axioms propext, Classical.choice, and Quot.sound
are allowed by the audit. No native-evaluation proof escape is allowed.
The CI run at the exact submitted head is the authoritative build record.
