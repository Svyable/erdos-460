# First principles: exact causal recurrence and inverse prefix problem

Base 11102288b8d9ca653de02710142dd96da0c94c44; Lean 4.36.0, core only. This is a finite reduction, not
a solution to the full strict anchored divergence question.

## Specification before proof

For n>=2 let B(n) be the accepted offsets in 1<=d<n, scanned in
increasing order, with the mark n reserved at zero. Write
W(n)=sum_{d in B(n)} 1/d. The question is W(n) -> infinity; its exact
negation is exists C, forall N, exists n>=N with W(n)<=C.
No unrestricted sum, proper-only sum, or average replaces this.
The rational executable weight is exact as a mathematical definition.
The formal transport from this core-only list/Rat implementation
to the repository's Mathlib Finset/real specification remains to be
checked separately; the offset recurrence and both rational quantifier
shapes themselves are kernel checked.

If S is the set of already accepted offsets strictly below d, define
the integer G(d,S)=d * product_{a in S}(d-a). Then accept d iff
gcd(n-d,G(d,S))=1. Indeed gcd(n-d,n-a)=gcd(n-d,d-a); include a=0
for the anchor. Coprimality with a product is conjunction over factors.

CausalRecurrence.lean implements this exact scan, proves bounds,
prefix stability, no duplicate offsets, equivalence to the greedy
acceptance relation and uniqueness, and the logical negation theorem.
No primality oracle, rough/proper split, or arbitrary cover is used.

## The inverse problem: which periods repeat an actual prefix?

Fix n>D>=1 and its actual greedy prefix. At each d<=D compute G_d from
its actual earlier selected offsets. Define F as the union of the prime
supports of G_d at accepted d. For each rejected d define R_d as the
nonempty prime support of gcd(n-d,G_d).

**Exact all-shift characterization (necessity written, sufficiency
kernel-checked via power divisibility).** A positive integer M repeats
this prefix at n+tM for every integer t>=0 if and only if:

* every p in F divides M;
* for every rejected d, at least one p in R_d divides M.

Sufficiency: induct on d. The previous history is identical. At an
accepted d, coprimality with G_d is preserved because every prime
factor of G_d divides M, equivalently G_d divides a sufficiently
large power of M. At a rejected d, the retained divisor continues
to divide the shifted mark. The Lean theorem scan_replay proves this
for any one shift; all multiples satisfy its same hypotheses.

Necessity: assume the whole progression repeats the prefix. At an
accepted d, if a prime p divides G_d but not M, some t>=0 solves
n-d+tM=0 mod p, contrary to acceptance. At a rejected d, suppose no
prime in R_d divides M. For any prime p|G_d that divides M, the mark
is already nonzero mod p, and stays so. For every remaining p|G_d,
choose a residue of t avoiding the unique forbidden class modulo p.
The Chinese remainder theorem simultaneously realizes these choices
with t>=0. The mark would then be coprime to G_d, contradicting the
repeated rejection. This uses ordinary CRT and finite factorization;
the necessity direction is not yet formalized in Lean.

Consequently the least positive period that repeats an entire
progression is squarefree. It is the product of F and the minimum
product set of extra primes hitting every R_d disjoint from F. This
is a weighted hitting-set problem with log p costs, but it describes
an actual greedy prefix, not a relaxed causal cover. It may have a
much smaller modulus than the full primorial through D. The included
certificate algorithm is feasible, NOT an optimizer.

## No-go theorem: all-shift periods must be superpolynomial

**Theorem (written elementary proof, with kernel-certified finite
sandwich and numerical assembly).** Suppose n>D>=1 and M>=1 is any
period reproducing the entire actual prefix through D at every n+tM
(t>=0). Put k=omega(M), the number of distinct prime divisors of M.
Then

    D <= (k+1)*((k+1)*(2^k+1)+2^k).

In particular, uniformly over all such seeds and periods,

    log M = Omega(log D * log log D)    (D -> infinity).

There is no family of polynomially bounded all-shift periods for
unbounded prefix lengths, whether or not the reciprocal weight of
those prefixes is bounded. This disproves the polynomial-period
construction proposed in the first revision of this PR. It does not
disprove the existence of bounded-weight endpoint sequences.

Proof:

1. **Survivors must be selected.** Every d in [1,D] with gcd(n-d,M)=1
   must be accepted: a rejection would have a retained blocking prime
   dividing both n-d and M by the exact all-shift characterization.
   Lean: coprime_modulus_forces under ReplayCertificate.

2. **Missing factors bound the number of selected offsets.** For any
   q>1 coprime to M, two accepted offsets a<d (including the anchor
   a=0) cannot coincide mod q. Otherwise q divides d-a, hence divides
   G_d, which must divide a power of M. This contradicts gcd(q,M)=1.
   Including the anchor, pigeonhole gives |S|+1<=q. Lean:
   accepted_residue_distinct, certificate_count_le. Combining (1)
   and (2), the number H of marks in [n-D,n-1] coprime to M satisfies
   H+1<=q (certificate_survivor_count).

3. **Elementary interval count.** For any interval of L consecutive
   positive integers, let H_L count those coprime to M. Write the
   distinct primes dividing M as p_1<...<p_k. Inclusion-exclusion over
   the squarefree divisor products gives

       H_L = L * product_i (1-1/p_i) + E,   |E| <= 2^k.

   Indeed the multiple count for each subset product differs from
   L divided by that product by at most one, and there are 2^k
   subsets. The empty subset contributes exactly L. Since p_i>=i+1,
   the product is at least product_i i/(i+1)=1/(k+1).
   Thus H_L >= L/(k+1)-2^k for *every* interval. No prime number
   theorem, Bertrand postulate, or analytic sieve is required.

4. Apply (3) with L=(k+1)*(2^k+1) to the interval [2,L+1].
   At least one integer q in that interval is coprime to M, so
   1<q<=(k+1)*(2^k+1)+1. Apply (3) again to [n-D,n-1], then (1)-(2):

       D/(k+1)-2^k <= H <= q-1 <= (k+1)*(2^k+1).

   Rearrangement gives the displayed finite bound. Lean:
   certificate_length_bound, conditional only on the two explicit
   counting inequalities furnished in this paragraph and step (3).
   The elementary inclusion-exclusion count and CRT necessity are
   written, not yet kernel-certified; their dependencies are not
   hidden behind a formalized asymptotic headline.

5. The finite bound is O((k+1)^2*2^k). Thus k=Omega(log D):
   otherwise the right hand side cannot reach D (for example,
   k<log(D)/(2 log(2)) fails for all sufficiently large D).
   Also M>=product_i p_i >= (k+1)!, so log M>=Omega(k log k)
   by retaining the largest half of the factorial factors.
   Substitution proves the asymptotic claim.

### Consequence for the prior construction

For a seed n_0>D and an endpoint n=n_0+tM with t>=1, the theorem
forces M to grow faster than D^A for every fixed A. Therefore
D>=n^epsilon for fixed epsilon>0 eventually fails, irrespective
of weight. The finite compression factors measured in the first
revision do not evade this obstruction. Do not allocate further
search to polynomial exact all-shift periods.

## Exact next obligation: one endpoint, not a whole progression

The existing written uniform admissible tail estimate (#43 Escape.md)
would turn fixed C,epsilon>0 and arbitrarily large n with
D>=n^epsilon and selected prefix weight <=C into a negative answer.
That remains a sufficient target. But the new theorem kills the
specific all-shift replay mechanism for achieving it.

Instead define candidate bits b_d and, independently of n, let S_{d-1}
be exactly their chosen earlier offsets. A single endpoint realizes
the candidate if and only if for every 1<=d<=D,

    b_d = true iff gcd(n-d, d*product_{a in S_{d-1}}(d-a)) = 1.

The sufficiency direction is kernel-certified by realize_plan; the
necessity direction follows immediately from the already certified
recurrence. This is a finite constraint problem on the endpoint
itself, not a requirement that all points of a long arithmetic
progression work. For each prime p<=D introduce n mod p; each accepted
bit excludes d mod p for every prime dividing its gap product, and
each rejected bit requires at least one such equality. These
constraints are exact for the chosen trajectory. CRT feasibility
alone does not bound the least positive realization; controlling that
least realization relative to D is the next construction problem.

The all-n positive direction remains independently open. No conclusion
about the original conjecture follows from the period obstruction.

## Exact residue constraints for a single endpoint

The new core Lean theorem plan_residue_iff proves both directions of
the single-endpoint formulation. Atom is an elementary core-only
definition of primality; atom_factor proves the required prime factor
existence, rather than assuming a factorization oracle. For arbitrary
bits and any n>D, let r_p=n mod p for every prime p<=D. Then the plan is
realized if and only if, at each d, its acceptance bit is true exactly
when there is no prime p<=d and earlier chosen offset a (anchor 0
included) with r_p=d mod p=a mod p.

Equivalently, fix the entire proposed selected set S including 0.

* Each prime p<=D has a single shared variable r_p, with allowed values
  those residues occupied by at most one member of S.
* Each rejected offset d requires at least one literal (p,r_p=d mod p)
  for an allowed residue with a unique selected owner a<d.
* The choices of literals across rejections must be simultaneously
  consistent. One prime cannot be assigned two different residues.

For the first condition, a repeated residue among selected offsets
would reject the later one. Conversely no repeated selected residue
can cause a selected offset to be rejected. For the second condition,
an earlier selected owner in the same residue is precisely a witness
to rejection. Any possible witness prime divides the positive gap,
so is at most d. The two conditions therefore exactly reproduce the
kernel-certified residue criterion. An assignment determines a
residue class modulo the product of primes through D by CRT. This
last CRT step and the partitioned-domain reformulation are written
deductions, not separate formal CRT lemmas.

### A local-but-globally-impossible plan

Take D=12 and proposed selected positive offsets {1,2,4,12}.
Every prime has an allowed residue and every rejected offset has a
nonempty individual blocker clause. Nevertheless this plan cannot
occur for any n>12. Accepted offset 2 forces n odd; accepted offsets
4 and 12 force n mod 3=2. Rejection at 6 must then be caused by prime
5, forcing n mod 5=1. Rejection at 10 must also be caused by prime 5,
forcing n mod 5=0. This is impossible. Lean theorem
conflict_plan_impossible proves the universal impossibility without
enumerating endpoints. The finite Python test separately checks that
both singleton clauses occur and that all other local tests pass.
This kills the relaxation that checks nonempty blocker clauses
independently. It does not kill the single-endpoint construction.

### Exact least-endpoint search

research/endpoint-solver.py implements complete finite search on
the above prime domains. It combines assigned residues via CRT
and retains a rejected-offset clause only while an unassigned
prime can satisfy it. For a partial congruence class a mod m,
the least integer >D in that class is a lower bound on every
completion's endpoint. This allows exact pruning against an
incumbent or an explicit cap. At a complete satisfying assignment
the least endpoint is returned. Exhausting all branches proves
infeasibility. The algorithm is not claimed to be polynomial-time
and is not a kernel-verified implementation.

The independent check enumerates the actual greedy scan over one
full primorial period for each D=1,...,12. This is exhaustive for
that depth because the residue criterion only depends on those
prime residues. Across all 8190 binary plans, the least endpoints
matched exactly, with 141 realizable plans (summed over depths)
and 282 inclusive/exclusive cap checks. Exactly one plan passed
the separate local checks but failed the simultaneous constraints
in this range: the D=12 example. These are finite results only.

### Next decisive obligation

Find an unbounded sequence of plans with bounded reciprocal weight
and a simultaneously feasible residue assignment whose **least
strict endpoint** is polynomial in D, or prove that no such plans
exist for a fixed bounded weight. Unlike all-shift periods, the
least endpoint can be far smaller than its modulus. The solver
makes that distinction explicit; neither existence nor impossibility
for an unbounded family is established. The written uniform tail
estimate and the real-valued specification bridge retain their
previous status.

## Causal lag and terminal-prime independence

See [CausalLag.md](CausalLag.md): kernel-checked exact delay and terminal-prime
perturbation theorems, sharp boundary controls, and scoped scan/novelty record.

## Reproduction

    lean -DwarningAsError=true research/CausalRecurrence.lean
    python3 research/causal-replay.py
    python3 -O research/causal-replay.py
    python3 research/endpoint-solver.py
    python3 -O research/endpoint-solver.py
    python3 research/lag-check.py
    python3 -O research/lag-check.py

Local exact pinned toolchain: 45 named declarations with only
propext, Classical.choice and Quot.sound; four kernel decision
controls. Independent Python Fraction weight control and two scan
implementations: 2497 prefixes, 3 shifts each, 1527 strict support
reductions; 1195 exhaustive small all-shift necessity controls and 3840 independent
interval counting controls. The finite squeeze was checked for each
of the 2497 constructed certificates. The new endpoint solver passed
8190 plan comparisons and 282 cap controls in both Python modes.
Example n=93,D=64: a feasible period 6915878970; the ratio of the
full primorial to this period is 16959287730191. This is not an
asymptotically cheap construction. A larger kernel decide regression
and a rational equality decide regression did not elaborate within
the default reduction mechanism and were excluded; their exact
integer/rational controls remain in Python. No external priority
search, no registration, no claim of an unconditional solution of the divergence question. Exact-head CI
and independent fresh-checkout replay pending.
