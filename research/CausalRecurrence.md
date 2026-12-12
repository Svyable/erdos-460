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

## Exact next obligation

The existing written uniform admissible tail estimate (#43 Escape.md)
would turn the following sufficient construction into a negative
answer: fixed C, epsilon>0, and arbitrarily large endpoints n with
D>=n^epsilon and prefix weight <=C. For a replay construction use
a seed n0>D and M satisfying the certificate, and endpoint n=n0+tM,
t>=1. We must bound the actual prefix weight and the resulting endpoint
size simultaneously. In particular if n0 is polynomial in D and
log M=O(log D), a fixed positive power cutoff is feasible. Neither
property is established for an unbounded family of seeds.

The primorial period has exponential rather than polynomial size in D;
the exact minimum-period problem now specifies where a construction
must save arithmetic information. It is a sufficient construction
lane, not a necessary condition for all possible countersequences.
A fixed prefix repeating forever is not enough; the uncontrolled
tail grows. The all-n positive direction remains open independently.
Do not infer any asymptotic result from finite compression factors.

## Reproduction

    lean -DwarningAsError=true research/CausalRecurrence.lean
    python3 research/causal-replay.py
    python3 -O research/causal-replay.py

Local exact pinned toolchain: 14 named declarations with only
propext, Classical.choice and Quot.sound; four kernel decision
controls. Independent Python Fraction weight control and two scan
implementations: 2497 prefixes, 3 shifts each, 1527 strict support
reductions; 1195 exhaustive small all-shift necessity controls.
Example n=93,D=64: a feasible period 6915878970; the ratio of the
full primorial to this period is 16959287730191. This is not an
asymptotically cheap construction. A larger kernel decide regression
and a rational equality decide regression did not elaborate within
the default reduction mechanism and were excluded; their exact
integer/rational controls remain in Python. No external priority
search, no registration, no new analytic claim. Exact-head CI
and independent fresh-checkout replay pending.
