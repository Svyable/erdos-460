# Multiplicative owner-capacity bridge for Erdős 460

Status: **unconditional finite Lean theorem**, not an asymptotic solution.
Branch: `research/multiplicative-capacity-lean-20261212`.
Lean 4.36.0. Depends only on core Lean and the already-certified
`research/causal-cut/Cut.lean` executable anchored greedy scan.

## Exact theorem

Let n be a positive anchor, K a positive scaling parameter (the
theorem itself allows K=0), and fix Q>0 and R≥0 with

    n < Q^(R+1).

Let claims be a **list of pairwise-coprime factors** p with deadline
offsets b, each satisfying all of:

* b appears in the increasing anchored candidate list 1..n-1;
* 2≤p, p divides n-b, and p does not divide n;
* every divisor g of n-b with 2≤g≤b is a multiple of p;
* Q≤p.

Then theorem `certified_deadline_mass` in `Integrated.lean` proves

    Σ_(p,b) in claims floor(K/b)
      ≤ R * scaledWeight K (Anchored n).

No greedy owner appears in the hypotheses or conclusion. The proof
constructs owners by applying the previous exact local-factor deadline
theorem, proves that each assigned owner c satisfies 0<c≤b and
p|(n-c), and uses the **full product capacity** of pairwise coprime
factors at each owner c:

    ∏ p ≤ n-c < n < Q^(R+1).

Hence no owner absorbs more than R claims. The elementary finite
weighted-transport theorem `bounded_fiber_charge` then charges all
deadline floors to actual greedy cost without double-counting.

Special cases certified in the same file:

* `large_factor_mass_additive`: n<Q², so R=1 and all
  qualifying large-factor deadline charges sum *without loss*.
* `cuberoot_factor_mass_two_charge`: n<Q³, so R=2 and total
  charges lose at most a factor 2.

The theorem handles an arbitrary number of claims, improving the
previous pairwise separation theorem.

## Certified sharpness obstruction

`additive_charge_counterexample` verifies directly in Lean that for
n=7, both distinct coprime factors p=2 and p=3 have certified deadline
b=1 and are acquired at the same accepted owner c=1.
The greedy list is [6,2,1,0], so for K=120 its scaled cost is 200,
whereas the two full deadline charges sum to 240. Consequently the
tempting additive inequality with coefficient 1 fails for Q=2.
The valid coefficient is R=2 since 7<2^3.
This is an exact finite counterexample, not merely a replay diagnostic. Factors need not be prime,
but must be pairwise coprime; repeated charges for a single prime
are *not* automatically valid.

## Proof gap remaining

For pointwise divergence of the Erdős 460 anchored greedy weight one
must find *uniformly for every sufficiently large n* certified
deadline families whose weighted reciprocal mass overwhelms the
capacity loss R. Nothing of that strength follows from the present
theorem, and it has not been proved.

In particular, large-prime families Q>sqrt(n) permit R=1 but their
simple prime-translate mass
    Σ_(p prime, sqrt(n)<p<n) 1/(n-p)
does not by itself establish uniform divergence. An **average**
obstruction follows by summing first over n in [N,2N], then over
offsets b: classical Chebyshev π(2N)=O(N/log N) and
Σ_(b≤2N)1/b=O(log N) yield bounded average mass. Hence this
high-prime-only sufficient family cannot supply a divergent
uniform lower bound. The analytic Chebyshev input and this average
argument are written reasoning, **not Lean-certified here**.
The hard case is medium and middle-height factors, for which R
grows and uncontrolled shared ownership remains a problem.

## Independent finite replay

`replay.py` enumerates true anchored greedy selections for all
n=3..240 and selected larger anchors including 210,512,1024,2310,4096.
It constructs earliest independent arithmetic deadlines for distinct
primes (not from the greedy set), then checks their actual owner,
deadline, max fiber size and the exact integer-scaled budget.

The replay covers 252 anchors, 9,515 actual deadline instances,
and 2,337 height thresholds, all PASS. These are regression checks,
not evidence for an asymptotic statement.

## Reproduce

From the repository root:

    bash research/multiplicative-capacity/check.sh
    python3 research/multiplicative-capacity/replay.py

The build script compiles `Capacity` and `Cut` into an isolated,
temporary OLean directory, checks `Integrated` with
`-DwarningAsError=true`, and deletes temporary build files.
The checked axioms are only `propext`, `Quot.sound` and (in the
integrated greedy existence theorem) `Classical.choice`. There
are no sorry, sorryAx, or custom axioms.
