# Exact fractional histories and deadline-filtered owners

**Scope:** finite unconditional formulations for the anchored Erdős #460 scan.
These results do not prove pointwise divergence or construct a bounded sequence
of complete greedy sums. The Lean declarations below are new to this research
module; no mathematical priority claim is made.

## 1. Exact continuous formulation of the complete greedy history

For a fixed endpoint n, let

    V = {a : 1 <= a < n and gcd(n-a,n)=1},
    R(b,c) iff b<c and gcd(n-b,n-c)>1.

The terminal offset n-1 belongs to V when n>=2. Consider real variables y(a),
one for each a in V, subject to

    y(c) >= 0,
    y(c) + sum_{b in V, b<c, gcd(n-b,n-c)>1} y(b) >= 1,
    y(b) + y(c) <= 1 whenever b<c and gcd(n-b,n-c)>1.

The cover inequality includes every eligible candidate. The edge inequalities
retain every pair conflict.

**Theorem.** Every feasible vector satisfies

    y(a) >= 1 on genuine selected offsets,
    y(a) = 0 on genuine rejected eligible offsets.

Consequently the exact finite optimum is

    min sum_{a in V} y(a)/a = S(n).

The genuine selected indicator attains the minimum. This is an equality for
the full same-endpoint sum, including the terminal term.

### Proof by scan order

1. Suppose c is genuinely selected. Every earlier candidate conflicting with
   c was genuinely rejected. By induction, every predecessor term in its
   cover inequality is zero. Therefore y(c)>=1.
2. Suppose c is genuinely rejected but anchor compatible. It has a genuinely
   selected blocker b<c. Induction gives y(b)>=1, while the pair inequality
   gives y(b)+y(c)<=1. Nonnegativity forces y(c)=0.
3. The indicator itself satisfies every cover clause and pair inequality.
   Multiplying coordinates by any nonnegative costs and summing proves the
   objective bound and its attainment.

The argument works for any finite naturally ordered directed conflict relation;
symmetry is unnecessary in the generic statement.

**Lean:** `OrderedGreedyHistory`, `FractionalHistory`,
`greedy_indicator_fractional`, `fractional_history_rigidity`,
`fractional_history_mass`, and `fractional_history_indicator` are in
`BridgeGeometry.lean`. The accepted arithmetic predicate is connected by
`greedy_ordered_history`, `weight_eq_offset_sum`,
`greedy_fractional_mass`, and `greedy_fractional_attained` in
`ModularDeadline.lean`.

The interval and subtraction bookkeeping is included in Lean. The bridge
does not replace the repository's definitions with an adjacent convention.

### Necessary qualification: isolated coordinates

Without upper bounds, the feasible vector need not equal the indicator.
On the one-vertex graph, y(1)=2 is feasible. The kernel checks this falsifier.
The theorem gives selected coordinates at least one. Adding y(a)<=1 on
selected coordinates forces exact equality on V. Positive reciprocal costs
already make the indicator an attaining minimizer.

This eliminates an integrality gap in the fully constrained formulation.
It supplies no lower estimate showing that the common optimum grows with n.

## 2. Every selected owner meets every prime deadline

Use the existing `Demand n p a`: p divides n-a, is not anchored, and is the
only possible prime no larger than a that could block that candidate. The
finite theorem `demand_owner` supplies a selected owner of p at an offset
at most a.

Define in translated coordinates

    Timely(n,z) iff
      for every p,a, Demand(n,p,a) and p|z imply n-a <= z.

This avoids taking an earliest deadline or introducing a minimizer. It means
that a proposed owner meets every independent demand for every prime it
would claim.

**Theorem.** Every actual selected translate is timely.

**Proof.** Given a demand for p|z, obtain a selected owner w>=n-a of p.
Distinct selected translates are coprime. Since both z and w contain p,
they must be equal. Therefore z>=n-a.

**Lean:** `selected_timely`.

### Composition with the conflict charge theorem

The theorem `deadline_filtered_candidate_charge` checks capacity only at
anchor-compatible, nonterminal **timely owner columns**. Candidate source rows
remain any desired finite set of eligible nonterminal rows. They are not
silently removed because the corresponding owner would be invalid.

For nonnegative row charges and valid nonnegative pair penalties, the bound is

    sum row charges - sum penalties + 1/(n-1) <= S(n).

This joins the prime-deadline constraints, the complete directed candidate
clauses, and simultaneous owner incompatibility in one finite theorem.

The general Lean bound permits conflict edges with endpoints outside the
timely column set. Such penalties still give a valid lower bound, but they can
credit a surviving column. Statements using isolation in the timely graph
must explicitly require internal edges. The n=5 falsifier below shows that
this distinction changes the conclusion.

The n=3771 exchange in README passes every deadline and every candidate cover
clause, but repeats prime31 at owners20 and82. Thus filtering owner columns
does not remove the need for conflict inequalities.

## 3. Rough candidates are isolated among timely owners

Suppose 1<x<n and every prime p dividing x satisfies p>n-x. Put a=n-x.

**Theorem.** The candidate x is itself timely. If z<n is timely and shares a
prime with x, then z=x.

This concerns hypothetical timely owner slots, not only actual selected ones.

### Proof

1. Each prime p|x has a demand at offset a. An anchored p would divide a,
   contradicting p>a. No different blocking prime can be at most a.
2. If a timely z shares p, the demand forces z>=x.
3. If z>x, then p divides z-x, but

       0 < z-x < n-x < p,

   which is impossible.
4. To check that x is itself timely, suppose a demand for a prime dividing
   x required a larger translate n-b>x. Then p divides (n-b)-x, again a
   positive integer smaller than p. This is impossible.

**Lean:** `rough_demand`, `rough_timely`,
`rough_timely_conflict_eq`, and `rough_timely_coprime_of_ne`.

The special case of offset1 is also formalized:
`first_demand` and `timely_coprime_first`. Every prime in n-1 has deadline1,
so every other timely column is coprime to the first owner.

### Consequence for the next construction

The forced rough owners can receive their full reciprocal charges. To add
new charge without overloading these isolated columns, choose additional
source rows that are not already covered by a forced owner. Removing only
the forced rows themselves is insufficient: later rejected rows may also
load a forced column.

The remaining objective is a joint one: forced mass plus a net certificate
on the residual rows, evaluated at the same n. No uniform estimate for this
residual net charge is proved here.

## 4. A finite overlap budget that kills prescribed charge families

The generic Lean theorem `capacity_sum_two_penalties` sums capacities over
an arbitrary finite column set. Every nonnegative edge penalty is counted
at most twice.

For a scaled seed, let H be its total mass, A a lower bound for its summed
column load per unit scale, O the summed reciprocal column cost, t the scale,
and P the total penalty. The finite hypotheses are

    H>=0, A>0, P>=0, A>=2H, tA<=O+2P.

**Theorem.**

    tH-P <= HO/A.

Indeed,

    A(tH-P) <= HO-P(A-2H) <= HO.

This is `scaled_seed_obstruction`. The theorem
`scaled_seed_with_remainder` additionally permits a charge remainder W:
if total row charge <=tH+W, then its net is at most W+HO/A.

The scalar elimination and finite penalty-counting steps are Lean theorems.
The following arithmetic specializations have written proofs and exact finite
replays; their asymptotic statements are not claimed as Lean theorems.

### 4a. Unfiltered owner columns: flat harmonic weights collapse

At odd prime n, give every nonterminal row the weight t/a. Let

    H = sum_{a=1}^{n-2} 1/a,
    O = sum_{odd a<=n-2} 1/a,
    A0 = (n-1)/4 + O/2.

Sum capacities over odd owner columns. Every odd row a shares factor2 with
each of its (a+1)/2 odd predecessors, including itself. Therefore

    t A0 <= O+2P.

Once A0>=2H, the net is at most HO/A0. The prescribed parity test first applies
at the odd prime29. At n=131 its full bound, including terminal1/130, is below
1/2, whereas the actual selected offsets1,2,4 already contribute7/4.

Since H<=1+log(n-2), this ceiling tends to zero along odd primes. It requires
capacities at every anchor-compatible column. Deadline filtering deletes
most of these odd columns, so the proof cannot be transferred to that model.

The stronger written finite theorem in `fixed-sieve-seed-wall.md` shows the
same failure after any fixed sieve depth. For fixed M>=1 and prime q not
dividing M, harmonic weights restricted by gcd(n-a,M)=1 satisfy the ceiling

    net <= (8 q^2 M / phi(M)) H^2/n

at every prime endpoint meeting the stated finite size conditions. Both the
endpoint dependence and the full column hypothesis are explicit.

### 4b. Timely columns with internal edges: the first owner is a bottleneck

Assume instead that every penalty edge has **both endpoints timely**.
The first owner is isolated, so its capacity receives no penalty credit.

For any odd n>=3 let H be the harmonic mass of all eligible nonterminal rows
and O the harmonic mass of eligible odd rows. The map a=2b preserves anchor
compatibility because n is odd. Hence

    even-row mass
      = (1/2) sum_{eligible b, 2b<n-1} 1/b
      <= H/2,

so O>=H/2. The first owner covers every eligible odd row. Its capacity gives
tO<=1, and therefore

    tH-P <= 2.

Adding a baseline charge1 at the first row forces t=0. This is a ceiling on
this particular harmonic seed family, not on the true S(n).

### Falsifier if the internal-edge hypothesis is omitted

At n=5 the eligible nonterminal rows are {1,2,3}, while timely owner columns
are {1,2}. Set

    lambda1=2, lambda2=1/2, lambda3=1/3,
    mu({1,3})=4/3.

This equals the baseline lambda1=1 plus harmonic scale t=1. The conflict
edge is external to the timely column set. Both surviving capacities hold:

    load(1)=7/3 = 1+4/3,
    load(2)=1/2.

Its net value is3/2, and terminal1/4 gives S(5)=7/4 exactly. Thus t need not
vanish when an external edge may subsidize the first column.

This is the smallest such external subsidy within eligible nonterminal
endpoints: n=2 has no column, and n=3,4 have no eligible external edge
incident to owner1. No minimality is asserted if arbitrary out-of-window
endpoints are permitted.

## 5. Verification ledger and exact remaining bridge

| Item | Status |
| --- | --- |
| Fractional rigidity, objective bound, and indicator attainment | Lean |
| Composition with the accepted anchored `Greedy` and complete `weight` | Lean |
| Selected-owner timeliness and deadline-filtered conflict charge | Lean |
| Static rough-owner timeliness and isolation | Lean |
| Finite column-penalty budget and scalar seed ceiling | Lean |
| Odd harmonic doubling, fixed-sieve counts, and asymptotic seed ceilings | Written arithmetic; finite instances replayed |
| Uniform growing net residual certificate at every large n | Missing |
| Increasing endpoints with uniformly bounded complete S(n) | Not constructed |

`bridge_replay.py` checks endpoints2..131 for timeliness, rough/first-owner
isolation, and harmonic doubling; it verifies the exact n=5 qualification
falsifier and the n=17,29,131 incidence ceilings. Checks stay active under
Python -O. The Lean files include positive, falsifier, and empty/boundary
examples; the dedicated workflow audits all named declarations at its exact
checkout.

The accepted definitions are stored once in `Finite/Core.lean`.
They were moved verbatim from the pinned parent `Finite.lean`.
`Finite` continues to re-export both Mathlib and this core. The workflow checks
the shared-definition text hash, builds `Finite`, and then compiles the two
research modules against the same constants. This supports independent builds
without substituting definitions in a diagnostic file.

**Next flip.** Construct endpoint-dependent nonuniform charges on rows left
after forced-owner incidences are removed, and bound the necessary conflict
penalties so that

    forced reciprocal mass + residual row charges - residual penalties

exceeds every fixed C for every sufficiently large n. A bound only on an
average, a positive-density family, a primorial family, or a truncated prefix
does not establish this implication.
