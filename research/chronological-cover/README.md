# Erdős #460: chronological cover, prefix rigidity, owner incidence, CRT height

**Status:** Lean-certified *finite* unconditional theorems, plus written
analytic walls. **NOT** an unconditional solution of Erdős #460.

**Repo:** `Svyable/erdos-460`; base
`e23fbccf0ecde59a2eb742a720a7e819bec3fddc`;
branch `research/chronological-cover-crt-20261212`.
Accepted selection is exactly `CausalCut.Anchored n` with initial
selected offset 0 and strict candidate range `0 < a < n`.
The real target is `CausalCut.Diverges`, not a compact-prefix limit.

## Lane 1. Jacobsthal correlations — theorem and wall

`ordered_scan_cover` proves *causal* rejection: for every candidate
b in an increasing scan, either b is selected or **some actual selected
owner c<b** shares a nontrivial divisor with n-b. This is stronger
than coverage by an arbitrary compatible final assignment.

`no_early_forces_atomic_divisor` proves by strong induction that if
no selected offset 2..D exists, **every prime p≤D divides n**.
The induction uses the exact ordering: if p were rejected by owner 1,
a divisor of p-1 would have a smaller atomic factor q dividing n
and n-1, which is impossible. `primorial_factor_pairwise` and the
already-certified exact trial-division prime test then give the full
**if and only if** (`D<n`):

    Anchored(n) ∩ [1,D] = {1}  ↔  P(D) | n.

`first_missing_atomic_selected`: if p<n is the least atomic prime
not dividing n, offset p itself is selected.
`no_one_owner_below_primorial_height`: if n<P(D) and D<n, a second
positive selected offset lies in [2,D].
`cheap_scaled_prefix_forces_primorial` and `rational_height_excess`
upgrade this into exact reciprocal-weight height:

    n<P(D), D<n, n≥2  =>  D+1 ≤ D * weight(Anchored n).

`square_cutoff_forced_escape` puts that second offset below the
square cutoff if also D²<n.

**EXACT WALL:** this forces **one** extra owner, not unbounded
T(d²<n). Even a uniform elementary bound P(D)>n for chosen
D≈sqrt(n) would only prove this one-escape statement. A genuine
multi-owner Jacobsthal/covering correlation is still missing.

## Lane 2. Owner column: spacing × product budget

`blocking_prime_divides_gap`: if p divides owner translate n-b
and later rejected translate n-d, then p divides d-b.
`repeated_blocker_spacing`: for two such blocked offsets d1<d2
using the *same p*, p divides d2-d1. For **odd offsets** and
p coprime to 2, the gap is at least 2p (`odd_blocker_twice_spacing`).

The exact finite joint incidence theorem is
`owner_aggregate_odd_incidence_budget`. Fix an actual accepted owner
b<n, cutoff b<D<n, pairwise-coprime factors p≥Q>0 dividing n-b,
all coprime to 2; associate each p with a strictly increasing list
of odd candidates d in (b,D] also divisible by p in n-d.
If n<Q^R then

    Σ_p (# candidates billed to p)
      ≤ (R-1) * (1 + floor((D-b)/(2*Q))).

The product capacity gives fewer than R distinct p at that owner;
spacing bounds the number of hits per p. All repeated hits and
multiple charges are included as **incidences**, not silently
identified with distinct rejected candidates or reciprocal mass.
`nineteen_primorial_two_resources` checks the exact 19# arithmetic
at owner offset 31 for factors 29 and 59 and blocked candidates
89 and 149. Its arithmetic check does not replay the 9,699,690-input
full greedy list in the kernel.

**EXACT WALL:** a reciprocal-weight *supply* of sufficiently many
rejections whose charge is not lost across owners is still missing.
The count bound alone is an upper capacity, not a positive lower
bound on selected weight.

## Lane 3. The bounded-adversary CRT height tradeoff

`grouped_owner_height`: for any owner resource groups with pairwise-
coprime factors per owner, actual common-integer divisibility forces

    ∏_owners ∏_p p  ≤  ∏_owners (n - owner).

`grouped_owner_count_height`: if all factors are ≥Q and there are
M factors in t owner groups, then

    Q^M ≤ n^t.

`impossible_grouped_crt_overheight` kills any proposed finite
schedule violating this exact height inequality.
`unique_small_crt_endpoint` proves uniqueness of a common endpoint
under one system of pairwise-coprime factor congruences whenever
the product modulus exceeds both competing endpoints. This is a
**necessary** global CRT correlation, not a contradiction by itself.

The exact `fake_compressed_crt_schedule_n13` is a **falsifier** of
any sufficiency claim based merely on local height, distinct prime
labels and enormous CRT modulus: n=13, owner groups (1,{2,3}) and
(3,{5}) satisfy all those relaxed checks and have modulus 30>13,
yet offset 3 is NOT accepted. A genuine earlier owner 1 owns factor
2 of n-3=10 and blocks the fresh factor 5.

`infinite_fresh_factor_rejection` strengthens this to all endpoints
n=10k+13 (k≥0): offsets 1 and 2 are selected, offset 3 is rejected,
and the fresh factor 5 divides n-3 but none of n,n-1,n-2.

**EXACT WALL:** global CRT uniqueness + per-owner product height
**do not force** a compressed schedule to be greedy-realizable.
Nor does bounded **owner count** follow from bounded reciprocal
owner weight: many very large offsets can have small total cost.
The requested same-n bounded lower **and deep** complete weight
has neither been constructed nor ruled out here.

## Verification

From repo root:

    bash research/chronological-cover/check.sh
    python3 research/chronological-cover/replay.py

`check.sh` recompiles all dependencies into a new temporary OLean
folder with `-DwarningAsError=true`, then checks each file including
`#print axioms`. Axioms are limited to Lean's standard `propext`,
`Classical.choice`, `Quot.sound`. There are zero `sorryAx` or
custom axioms. No Mathlib is required for this isolated proof stack.

`replay.py` independently uses exact integers, gcd and rational
fractions. It checks over 44,000 full-prefix rigidity equivalences,
a further exact rational-height sample, thousands of odd
owner-incidence capacities, and both positive/falsifier CRT tests.
It explicitly refuses to run under Python `-O` (assertions stripped).
This is finite verification, NOT an asymptotic proof.

## Next decisive flip

Prove a **same-endpoint** analytic *lower supply* of mutually
compatible middle-band demands, after charging each greedy owner
with its actual gap/product constraints, or exhibit a single
unbounded sequence n_j whose **entire** anchored rational weight
remains bounded. One cannot add independent lower and deep claims
verified on different endpoint sequences, and one cannot upgrade
primorial-only statements to full pointwise divergence.
