# Simultaneous blocking at one endpoint

Fix **any finite number k of consecutive dyadic shells**. At every
sufficiently large integer scale A, there are arbitrarily large even n
above 2^k A for which **every** prime t in [A, 2^k A) satisfies

* t does not divide n, so the shell keeps t.
* The least prime divisor of n − t is strictly below A.

[PacketBlocking.lean](PacketBlocking.lean) proves this in
`simultaneous_dyadic_shells`. The same n works for all k shells. Each
shell is nonempty, all vertices are outside-blocked roots, and there are
no internal targets, cross-shell blockers or rough survivors. The proof
also works for any fixed integer expansion factor G in place of 2^k.

The threshold A₀ depends on k. The result puts no useful upper bound on
n relative to A. It rules out obtaining positive rough weight from any
fixed number of these prime shells uniformly in n. It leaves open growing
numbers of scales tied to n, contributions from other offsets, and
Erdős 460(i) and (iii).

## How one endpoint can do this

1. [PacketCapacity.lean](PacketCapacity.lean) uses Chebyshev's bounds to
   show that the number of targets is at most 2G π(A). After removing
   any fixed finite sieve P, at least π(A)/2 unused odd primes remain
   strictly below A for all sufficiently large A.
2. [PacketSieve.lean](PacketSieve.lean) chooses P so that
   ∏(1 − 1/p) ≤ 1/(4G) for G ≥ 1. The proof uses integer weights
   ⌊N/m⌋ on dyadic intervals. Taking a largest remaining residue class
   at each p leaves at most π(A)/2 exceptions.
3. [PacketCRT.lean](PacketCRT.lean) assigns a fresh unused prime to each
   exception. It combines all these congruences with n even and n ≡ 1
   modulo every target. The actual least divisor may be smaller than
   the assigned prime.

## Why the bottom cannot stay fixed

[PacketLimit.lean](PacketLimit.lean) proves two complementary statements.

* `packet_residue_iff` reduces feasibility to a finite search. Put
  M = ∏_{3 ≤ q < A, q prime} q. A single m below M must agree with
  each target t modulo some q in this product. Any such m lifts to
  arbitrarily large even endpoints retaining every target.
* `fixed_bottom_limit` gives a finite length bound for each A ≥ 3,
  uniform in n. For each m, choose a nonzero residue different from m
  at every q. Dirichlet's theorem gives a prime t > A in the resulting
  progression. Maximize over the finitely many m. A long enough interval
  contains an offending prime for every n. Its least blocker is at least
  A, which by itself does not imply that it is rough.

[check_packet.py](check_packet.py) checks these finite examples with
ordinary integer arithmetic. Counts refer to residue classes m modulo M,
before imposing parity and retention by the Chinese remainder theorem.

| A | M | One shell | Two shells | Three shells | Maximum depth |
|---:|---:|---:|---:|---:|---:|
| 8 | 105 | 24 | 0 | — | 1 |
| 16 | 15,015 | 937 | 10 | 0 | 2 |

For A = 16, the example in `PacketBlocking.lean` checks n = 2,606 by
kernel reduction. In increasing order of the twelve prime targets in
[16,64), their least blockers are 3, 13, 3, 3, 5, 7, 3, 11, 3, 3, 3, 5.

At A = 2,048 the script constructs one 94,028-bit endpoint. All five
shells retain every prime (255, 464, 872, 1,612 and 3,030), and the
script recovers each least blocker by scanning primes in increasing
order. These are regression tests. Lean proves the general results.

## Checking the dependency in #363

After building the original eight modules as in the
[workflow](../../.github/workflows/actual-prime-shell-paths.yml), run
`lake env python3 research/actual-prime-shell-paths/check_removal.py`.
The script verifies the source, manifest and toolchain blobs against
[the reviewed revision](https://github.com/Svyable/erdos-460/commit/f5f34e99f82371207f89d8b147ed28267e0f1610).
It compares a baseline, deletion of `full_external_shell` and its audit,
and restoration. The reduced donor must still pass kernel replay. The
unchanged client must fail at the use in `full_outside_iff` and pass
again after restoration. This tests the dependency of that proof.

---

# How many prime offsets can be blocked from below?

For **every integer A ≥ 6** and every lower bound N, some even n ≥ N with
n > 2A has both of the following properties.

* Every prime t in [A,2A) is retained, meaning t does not divide n.
* The least prime divisor of n−t is below A for every such t.

For 3 ≤ A ≤ 5 the two properties are incompatible at even n > 2A.
[ExternalSharp.lean](ExternalSharp.lean) proves the equivalence in
`PrimeShellPath.full_outside_iff`. In particular, all the prime offsets in
this full shell are roots and none is rough. The weighted share of rough
roots can be zero even at arbitrarily large scales and arbitrarily late
endpoints. The construction below treats a single shell. The result above
covers arbitrary finite packets with a moving bottom scale.

## Why the threshold is six

In [ExternalWitness.lean](ExternalWitness.lean), for A ≥ 18 take the first
c ≥ A congruent to 4 modulo 30. Then c < 2A. The three positions c−1, c,
c+1 are composite by divisibility by 3, 2 and 5 respectively. For each
shell prime t this gives 2 ≤ |t−c| < A. Put

    n = c + (N + 2A + 1) · (2A + c)!

Then t does not divide n. Every prime through |t−c| divides n−c, so
the least prime dividing n−t equals the least prime dividing |t−c|.
The same proof handles A = 6 through 17 using six small centers checked
in the kernel. At A = 4 or 5, both 5 and 7 would have to use 3, impossible
since their difference is 2. At A = 3 no odd prime is small enough.

## What a packet still certifies

[ExternalRoots.lean](ExternalRoots.lean) separates the roots of #343
into rough survivors, roots blocked in another selected shell, and roots
blocked outside the packet. The partition works for arbitrary additive
weights, including 1/t. `mem_survivors_iff` identifies the first class
with `RoughOffset` inside the chosen prime shells. For any desired rough
weight B on these shells, the exact test is whether the total root weight
is at least B plus both blocked weights. The translate 1 is handled separately.
`packed_survivor_bound` subtracts the external cost directly from the
packed path estimate in #343.

Let n be even, q the actual least prime dividing n−t and g = t−q. For a
nonempty group of k external targets sharing g and satisfying t ≥ L,

    2 · ∏_{i=0}^{k−1} (max(3,L−g) + 2i) ≤ n−g.

Indeed each q divides n−g. The q are distinct odd primes, so 2 times
their product divides n−g and successive q increase by at least two.
`pooled_external_dvd` charges one factor n−g per occupied gap across
all chosen shells, including for a restriction g ≤ 2H. A prime used at
different gaps is counted with multiplicity. `external_reflection` uses
the least-divisor alternative from #309 with its minimality premise proved.

At A = 8, n = 38, the offsets 11 and 13 give 27 and 25, so q = 3 and 5.
Both gaps are 8 = 2H for H = 4. The two bounds meet exactly at
38−8 = 2·3·5 = 5(5+1). The same two edges recur at 38 + 4290k.

## Reproduction

The [workflow](../../.github/workflows/actual-prime-shell-paths.yml) compiles
the modules in dependency order with Lean 4.36, runs `leanchecker`, checks
the named axiom reports and runs [the trial-division controls](check_external.py).
The Python checks are finite regression tests. The general statements
are proved in Lean. AI-assisted development for [issue #310](https://github.com/Svyable/erdos-460/issues/310).

---

# Actual prime-offset path ledger at one n

Written theorem plus Lean candidate of the actual least-blocker map and boundary budget. Existing #306/#307/#311 already establish generic owner/gap charging; not re-claiming those. This connects the generic path budget to the real prime-offset graph, not the full greedy graph. No pointwise divergence claim.

For n≥2A and A≥3 let P be the primes A≤p<2A with p∤n. Let m=|P|. A prime offset p is rough when every prime divisor of n−p exceeds p (including n−p=1). Otherwise let q be the least prime divisor of n−p. Because p∤n, q≠p. If q≥A, q is itself in P: if q divided n then q would divide p and, as both prime, equal p, contradiction. Put the directed edge q→p for precisely these internal targets. Otherwise the nonrough offset is an external root. A rough offset is a rough root. Let r be the combined number of roots and E=m−r.

**Actual boundary:** shell width is smaller than q, so n mod q=p−q uniquely determines p. Thus each vertex has at most one predecessor and successor; all edges increase. Finite paths are disjoint. Even more simply, let T be the internal targets and O their unique predecessors. Then the edge gap sum is Σ_T p−Σ_O q = Σ_(P∖O) p−Σ_(P∖T) q ≤ r(A−1) since both complements have r members in the shell. This is a direct finite accounting identity, not a conditional path assumption.

**Height pincer (written):** every edge gap δ=p−q is a positive even integer, and q divides n−δ. If a gap occurs bδ times, its distinct prime predecessors in P have product dividing n−δ. Therefore A^bδ≤n−δ, and bδ≤B=floor(log n/log A). Counting distinct even gaps from the bottom, the i-th ordered edge gap is at least 2ceil(i/B). Hence

    r(A−1) ≥ 2 Σ_(i=1)^E ceil(i/B) ≥ E²/B + E.

The last gap is exactly r0(B−r0)/B for E=Bq0+r0 with 0≤r0<B. Or improve the bound using actual capacities bδ=#(q∈P:q | n−δ) independently for each allowed δ, sorted by increasing δ. This is an exact same-endpoint inequality. It prices both rough and external roots, not rough roots alone. Even if we could eliminate all external roots, the lower bound on rough counts at many shells remains too weak to certify divergent reciprocal mass; the problem stays open.

The candidate Lean declarations `pred_mem_shell`, `pred_injOn`, `actual_shell_budget` and `gap_power_capacity` verify the real finite map, telescoping boundary and divisor power capacity. The gap histogram sorting inequality is written-only in this snapshot. Exact independent checker uses the actual least prime factor, no greedy approximation, and verifies path degrees, boundary, per-gap capacities and both inequalities for all n≤20,000 and each full dyadic shell A=4..256. Do not use this as a claim about general (i)/(iii).
