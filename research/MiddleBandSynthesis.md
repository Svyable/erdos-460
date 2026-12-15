# Erdős #460 — unconditional resolution attack, exact status

Date: 2026-12-11. Labels: PURE = Lean exit 0, standard axioms, zero sorry.
WRITTEN = human proof not Lean-checked. COMPUTATIONAL = exact finite replay.
OPEN = not proved. No resolution is claimed in this note.

## Exact target

Anchored (Er77c): a0=0, a_k least > a_{k-1} with gcd(n-a_k, n-a_i)=1 for
0<=i<k. Unanchored (ErGr80): a0=n dummy, 1<=i<k, no anchor.
Truncated weight S(n)=sum_{0<a_i<n} 1/a_i. Question: S(n)->infinity?
Truncation essential: untruncated contains n+p for all primes p>n.
Shift U(n+1)={1} union (1+B(n)) (WRITTEN, Escape.md) makes divergence
equivalent across conventions. One open gate: liminf S(n)=infinity or <infinity.

## PURE Lean core (this pass)

research/EscapeFormal.lean, core-only Lean 4.36.0, exit 0 with
-DwarningAsError=true, zero sorry, axioms subset of standard three
(19 theorems printed; greedy_unique only Quot.sound):
- exact greedy definition both conventions, existence by scan + uniqueness;
- rough marks forced; offset 1 selected;
- primorial prefix killing, first escape, converse, prefix iff, weight=1;
- exact shift U(n+1)={1} union (1+B(n)), weight diff in (0,1/2],
  divergence equivalence across conventions;
- elementary dyadic shell bound (shell <=1, strictly weaker than Selberg
  O(1/log A), which is NOT formalized);
- small-prime charging injection count bound;
- CONDITIONAL middle-band reduction assuming named MiddleBandBound
  hypothesis, explicitly not proved.
Checker research/check_middle_band.py: positive/falsifier/boundary controls,
PASS under python3 and python3 -O (n=3..199, primorial prefixes,
n=10 offset 5 falsifier).

## WRITTEN reductions already in repo

- Primorial prefix: n divisible by all primes <=Y kills 2<=a<=Y except a=1;
  converse least omitted prime q survives; D=O(log n).
- First escape window through 2q exact; CRT prescribes rough/proper split
  with selection fixed (mechanism kill, PR #43).
- Selberg shell tail: any pairwise-coprime selection, shell (A,2A] costs
  O(1/log A); tail a>=n^theta is O_theta(1).
- Half-scale deficit (SD-k): W_X + C_X(kappa) >= baseline/log X +
  missing medium-prime mass/log X; kappa=1/2 baseline exactly zero.
- Long-range budget: regular witnesses o(T), T=log log n; exceptional
  classes E1 short quotient p>X^(1-delta), E2 delay a>Cp, E3 owner
  multiplicity >J must carry >=cT-o(T) on bounded-W sequence.
- Global CRT barrier: local height/unique labels/activation/bounded owner
  cost alone saturate slabs; actual saturated slab forces CRT modulus
  Q_k with log Q_k >> log n, residue exactly n. Compression is the point.
- Cluster/Fourier barrier: global moments/Fourier cannot see sqrt cluster;
  cofactor depletion identity is arithmetic test that sees it.

## Literature boundary

No known theorem resolves pointwise liminf either way. Li arXiv:2606.17955
is #1210 extremal average/almost-all; sandwich f<=S<=M gives density-one
asymptotics and proper-only finite liminf, exceptional set too large to
exclude sparse bounded subsequence. Chojecki rough f(n)->infinity pointwise
would suffice, known average only. EES a_k<k^(2+o(1)) useless reciprocal;
a_k<<k log k conjectured would settle, unproved. No fc 460.lean, no Palomar
entry found. Pointwise resolution either direction would be new.

## Positive / negative attacks (this pass, WRITTEN/COMPUTATIONAL)

Positive (MiddleBandPositive.md): sharp shell deficit SD, regular witnesses
o(log log n); bounded W forces E1/E2/E3 exceptional mass >=c log log n.
Exact cancellation kappa=1/2; local charging false in relaxation.
Negative (MiddleBandNegative.md + negative.c): primorial middle weight
grows Y=7..41 (0.168 to 1.173, forced-rough 0.911 at Y=41), primorial beats
multiples/random CRT tested; early-owned blockers provably cannot cover
n^(1/4) shell; intermediate owners must supply mid-prime mass >=c'/K^2.
No bounded sequence found; primorial divergence not proved.

## Next mandatory lemma (exact)

Either (positive) uniform feasible owner-cover dual charges across dyadic
scales L=(log n)^A to n^epsilon with total ->infinity, controlling E1/E2/E3
union o(T) on bounded-W sequences via global CRT compression/cofactor
depletion; or (negative) explicit n_j->infinity with
sum_{a in B(n_j), Y_j<a<sqrt(n_j)} 1/a <= C for primorial/CRT starts,
prefix and tail already controlled. Finite computation, density-one,
average, proper-only, untruncated, conditional sieve inputs do not close it.

## Blockers

- Local clone of Svyable/erdos-460 tripped execution-risk check; no build/
  git inside clone. Standalone Lean compiled outside clone; PR via GitHub API.
- Analytic sieve inputs (linear sieve constants, Selberg shell) WRITTEN,
  not Lean-certified in this pass. Formalizing them is multi-thousand lines
  and still leaves E1/E2/E3 gate.
