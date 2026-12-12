# Greedy coverage, modular deadlines, and finite capacity

**Status:** unconditional finite results; not a resolution of Erdős #460.
No priority claim. The dedicated workflow compiles the complete module against
Lean 4.36.0 and audits all 18 named declarations. The exact workflow checkout,
exit status, and axiom lists are the certification record for each head.

The earlier eight declarations were certified at
`79efa9599d04950028b24d4744c1635ea6b012fe` by
[run 48945513136](https://github.com/Svyable/erdos-460/actions/runs/48945513136).
Certification of additions must use the newer head's own run; the earlier
success does not certify a later commit. This draft is not merged or submitted
to an upstream project or problem registry.

## Exact model and scope

Fix an integer n >= 2. Select offset 0. Scan offsets 1 <= a < n in increasing
order, selecting a exactly when gcd(n-a,n-b)=1 for every previously selected b.
Let B(n) be the selected offsets and S(n)=sum_{a in B(n), a>0} 1/a.

The existing `Finite.lean` predicate `Greedy true n A` uses positive translates
A={n-a : a in B(n), a>0}. It excludes the anchor n and includes the terminal
translate 1. `weight n A` equals the full S(n). Every theorem here concerns
one and the same n; there is no density, average, or endpoint substitution.
The module imports `Finite`, not the challenge file with open proof holes.

| Offset notation | Lean translate notation |
| --- | --- |
| Candidate a | x=n-a |
| Owner c <= a | Selected z=n-c >= x |
| Anchor compatibility | Nat.Coprime x n |
| Cost of owner c | 1 / ((n-z : Nat) : Real) |
| Terminal offset n-1 | Selected translate 1 |

## Main history constraint: all candidate rows

An anchor-compatible candidate x is either selected, or shares a prime with a
selected translate z>x. Equivalently, some z in A satisfies

    x <= z and (x=z or not Coprime(x,z)).

This is `candidate_owner`. Under pairwise admissibility and anchor compatibility,
requiring this condition for **every** candidate x in [1,n) is also sufficient
for the greedy rule: if a supposedly available x is not selected, the required
z cannot equal x, and its gcd witness contradicts availability. This is the
Lean equivalence `greedy_iff_candidate_cover`.

Thus independent prime deadlines are only some of the necessary clauses.
A row with two possible blocking primes requires a disjunction: at least one
must already have an owner by that row. Assigning each prime an unrelated later
deadline can lose that requirement.

## Finite weighted covering theorem

The generic `finite_cover_charge` proves weak duality directly by grouping
demands at their actual owners. Let P be finite, charge(p)>=0, and suppose each
demand p has an owner z in a finite set B with incidence R(p,z). If, for every
z in B,

    sum_{p in P, R(p,z)} charge(p) <= cost(z),

then sum_{p in P} charge(p) <= sum_{z in B} cost(z). The proof uses a finite
owner choice and sums its fibres. It does not assume distinct demands have
distinct owners. Incidences that the actual history does not use are permitted;
nonnegativity makes the capacity condition conservative.

Two arithmetic specializations are proved, including the terminal contribution.

### 1. Independent prime deadlines

A `Demand n p a` means:
- 0<a<n, p is prime, p divides n-a, and p does not divide n;
- every prime q dividing n-a with q<=a equals p.

If the row is selected, p is claimed there. Otherwise a blocking prime divides
a positive offset difference at most a, and hence must equal p. The anchor
cannot own p. Therefore p has a selected positive owner c<=a
(`demand_owner`).

For finite Q with valid deadlines D(p), choose nonnegative charges lambda(p).
The following capacity condition is entirely determined by n and the demands:

    for every 0<c<n-1 with gcd(n-c,n)=1,
    sum_{p in Q, c<=D(p), p divides n-c} lambda(p) <= 1/c.

Then `deadline_fibre_charge` proves

    sum_{p in Q} lambda(p) + 1/(n-1) <= S(n).

Only anchor-compatible slots need capacity inequalities. This filter matters:
an arithmetically possible residue can be unavailable because of the anchor.
Each simultaneous owner group is charged once, regardless of its size.

### 2. Every candidate row

Take any finite set Q of offsets a with 0<a<n-1 and gcd(n-a,n)=1.
Choose nonnegative charges lambda(a). Require

    for every 0<c<n-1 with gcd(n-c,n)=1,
    sum_{a in Q, c<=a, gcd(n-a,n-c)>1} lambda(a) <= 1/c.

Then `candidate_fibre_charge` proves

    sum_{a in Q} lambda(a) + 1/(n-1) <= S(n).

The Lean statement uses translates and includes x=z explicitly; for x>1
this agrees with the displayed gcd incidence. This theorem retains every
multi-prime candidate clause. It still requires a valid capacity certificate;
choosing charges is a separate mathematical problem.

## Higher-order product residues

Set rho_n(M)=1+((n-1) mod M), the least positive offset residue. If M divides
n-c with 0<c<n, then rho_n(M)<=c (`rho_le_offset`). The value is positive:
when M divides n, rho_n(M)=M, not zero.

For a finite set H of distinct primes dividing one selected translate, their
product also divides that translate (`prime_product_dvd`). Consequently

    rho_n(product_{p in H} p) <= c <= D(p) for every p in H.

These are `group_owner_rho` and `group_deadline_rho`. Pairwise residue tests
are only a relaxation of this simultaneous group condition.

The earlier `deadline_charge` remains available: if every pair in Q has
rho_n(p*q)>min(D(p),D(q)), owners are distinct and sum 1/D(p)<=S(n).
The new fibre theorem handles sharing without an injectivity assumption.

## Principal falsifier: the first missing history clause

At n=44, the complete genuine offset history is

    B = [0,1,3,5,7,9,13,15,21,25,27,43].

Replace offset 9 by 19 and 37:

    F = [0,1,3,5,7,13,15,19,21,25,27,37,43].

The fake family is pairwise coprime in translates, includes the anchor and
terminal, contains every forced rough row, and meets **every** independent
prime deadline. The changed primes are 5 and 7: their earliest singleton
deadlines are 19 and 37, respectively.

But at offset 9, translate 35=5*7 is coprime to the anchor 44 and to every
earlier fake selected translate. The greedy rule must select it. Neither
prime has been claimed early enough in F. The all-candidate cover fails there.

The fake reciprocal total is even smaller:

    S(44) - sum_{a in F, a>0} 1/a
      = 1/9 - 1/19 - 1/37 = 199/6327 > 0.

The Lean kernel checks the finite fake family's admissibility, anchor
compatibility, missing row, and `fake44_not_greedy`. The complete demand,
rough-row, and minimality checks are computational and explicitly separate.
`history_replay.py` checks all preceding n>=2 in the stated fake-family class.
Thus the falsifier concerns a specific proposed sufficiency claim, not #460.

## Strict gain over the complete pairwise clique bound

At n=73, the only feasible nonsingleton demand groups are {2,3}, {5,7},
and {5,13}. Relevant earliest deadlines are

    D(2)=D(3)=1, D(5)=8, D(7)=24, D(13)=60.

All other demanded primes p have D(p)=73-p. The maximum weighted clique takes
one of {2,3}, prime 5, and every other demanded prime except 7 and 13.
This is the full graph maximum, not a hand-picked subgraph.

Use the following nonnegative charges:

| Prime | Charge |
| --- | --- |
| 2 | 1 |
| 3 | 0 |
| 5 | 13/120 |
| 7 | 1/60 |
| 13 | 1/60 |
| Every other demanded p | 1/D(p) |

Every feasible owner slot passes its capacity inequality. Relative to the
maximum clique, the changed contribution rises from 1/8 to
13/120+1/60+1/60=17/120: an exact gain of 1/60. Including terminal 1/72,

    previous complete clique bound = 1514931017/670269600,
    new certified rational charge = 1526102177/670269600,
    actual S(73)                  = 1542858917/670269600.

`group_replay.py` checks these values with exact fractions and the complete
history, independently of any numerical optimizer. This gain uses weighted
alternative owner groups. It is distinct from the next triple-residue example.

## Pairwise compatibility does not imply group compatibility

At n=619, primes 5,7,11 have deadlines 54,38,36. Their pair products have
anchor-compatible slots:

| Pair | Positive common slot | Earlier deadline |
| --- | --- | --- |
| 5,7 | 24 | 38 |
| 5,11 | 14 | 36 |
| 7,11 | 3 | 36 |

Yet 5*7*11=385<619 and rho_619(385)=234>36. No owner can serve all three.
The actual greedy owners are 5->14, 11->14, 7->38. The replay also distinguishes
the unfiltered first witness n=614 from this anchor-compatible example.

## A stronger tempting dual claim also fails

Assigning every actual selected nonterminal row its full reciprocal charge
does not always satisfy the candidate capacities. The first endpoint found
by the exact replay is n=185. At possible owner slot c=31, the candidate
translate is 154=2*7*11. It shares a factor with selected rows

    a=52: n-a=133=7*19,
    a=64: n-a=121=11^2.

Both rows are later, but their charges overload that slot:

    1/52 + 1/64 - 1/31 = 67/25792 > 0.

This only falsifies the proposed canonical choice of charges. It does not
falsify finite weak duality, rule out other certificates, or construct a bounded
subsequence of S(n).

## Earlier quotient-shadow results and controls

The previous finite results are preserved and audited:
- `suffix_max`: a selected translate is the largest remaining available
  positive integer after removing the anchor and earlier selected translates.
- `quotient_shadow`: if m is selected and d>1 divides m, a larger multiple
  d*k<n must be blocked by a prime dividing k but not m.
- `prime_shadow_deadline`: when k is prime and unanchored, its owner is
  strictly earlier than the shadow offset.

The original replay retains smallest falsifiers n=8 (anchored quotient prime),
n=19 (two prime obligations sharing one owner), and n=20 (a blocker need not be
smaller than the delayed divisor), plus n=11 modular exclusion below product n.
It checks two independent scans on all n=2,...,240 and exact rational weights.

## Exact analytic wall

All arithmetic statements above are finite and unconditional. They provide
valid lower bounds on the full S(n), and the cover equivalence identifies the
history clauses that a prime assignment must satisfy. They do not prove that
the lower bounds grow at every large endpoint.

A sufficient next flip is the following uniform certificate theorem, stated
entirely at the same n:

    For every C>0 there exists N such that, for every n>=N, there are a finite
    candidate set Q and nonnegative charges lambda satisfying all capacities
    in the candidate-fibre theorem, with sum lambda + 1/(n-1) > C.

The required certificate may depend on n. Neither averaging over endpoints,
a density estimate, nor a primorial-only family proves this quantifier.
No such uniform certificate construction is supplied here.

Equivalently for the backward attack, S(n)<=C forces every valid finite
certificate at that same n to have total at most C. Contradicting this
constraint uniformly is still open in this work. The cover linear relaxation
does not impose pairwise admissibility on its possible owners, so equivalence
of full greedy history must not be transferred to the relaxed optimization.

Conversely, bounded values of either the prime or candidate lower bound along
some sequence only kill that lower-bound route. A counterexample to #460 still
requires actual increasing integer endpoints with their complete S(n) uniformly
bounded, including CRT height and the full tail. No such endpoints are claimed.

## Reproduction and certification

The repository pins:
- Lean `leanprover/lean4:v4.36.0`;
- Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

At the exact commit:

```sh
lake build Finite
lake env lean -DwarningAsError=true research/modular-deadline/ModularDeadline.lean
python3 research/modular-deadline/replay.py
python3 -O research/modular-deadline/replay.py
python3 research/modular-deadline/group_replay.py
python3 -O research/modular-deadline/group_replay.py
python3 research/modular-deadline/history_replay.py
python3 -O research/modular-deadline/history_replay.py
```

The dedicated workflow compares its checkout with the event's exact head,
checks the toolchain and Mathlib revision, builds `Finite`, compiles the module
with warnings treated as errors, rejects proof placeholders/custom declarations,
and verifies the transitive axioms of all 18 named targets. Only
`propext`, `Classical.choice`, and `Quot.sound` are allowed.
The finite Lean examples use kernel `decide`, not native evaluation.
Computational replays use explicit checks that remain active under Python -O.
