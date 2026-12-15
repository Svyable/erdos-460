# Erdős #460 — prior-art / novelty audit (PR #43 escape window, PR #46 middle band)

Date: 2026-12-11 (CST). Scope: mechanisms in
`~/workspace/erdos460-resolve/{SYNTHESIS,positive,literature,Escape}.md`
(+ `negative.md` for the primorial middle band), checked against primary /
near-primary web sources. **No novelty claim is made without evidence.**
Search-negative below means: the exact formulation was not found in the
searches listed in §4 — it is not a proof of priority.

Verdict labels (only these four):
**documented** = stated in a cited source;
**standard corollary** = short derivation from documented inputs, no new
idea needed;
**search-negative potentially novel** = exact combination/formulation not
found, ingredients documented;
**novel with evidence** = would require a positive priority argument
(e.g. exhaustive bibliographic coverage) — **no mechanism below earns this
label on this audit's evidence.**

## 0. Headline

- Pointwise truncated divergence / finite liminf: **open, documented as
  open** [1]. A resolution either way would be new; none is claimed in
  PR #43/#46.
- Documented, do not claim: rough-forced reduction `f(n)` (Chojecki) [1];
  Li's #1210 average/almost-all sandwich, proper-only finite liminf,
  pointwise `(2+ε) log log n` upper bound [2][3]; linear-sieve `f/F`,
  Buchstab–de Bruijn, Selberg upper sieve [3][4][5]; CRT prescription in
  general, and Li's CRT far-rough extremal examples with exponential
  modulus / no limsup consequence [3, §10].
- Search-negative potentially novel (exact formulations, ingredients
  standard): (i) CRT prescribing *arbitrary* rough/proper split on the
  first escape window with the greedy selection held fixed;
  (ii) the shell-deficit identity (SD) with baseline
  `log((1-κ)/κ)/log X` and exact cancellation at exponent `κ=1/2`;
  (iii) the E1/E2/E3 exceptional-witness trichotomy forcing
  `≥ c log log n` exceptional mass on bounded-`W` sequences;
  (iv) the global-CRT-compression / local-relaxation-saturation barrier
  as formulated for the greedy schedule.
- Everything else audited is a standard corollary (shift equivalence,
  primorial prefix/first escape, Selberg shell tail, middle-band
  reduction, owner/gap/load charging, primorial reduction).

Notation warning: Sven's `κ` is a prime-size exponent (`p ≤ X^κ`).
Sieve literature's `κ` is sifting dimension (here dimension 1; Li also
uses `κ=2` for a two-class beta sieve and `κ(p)` premium weights [3]).
The `κ=1/2` cancellation is **not** the dimension-1 sifting limit `s=2`,
though both trace to the same linear-sieve constants; conflating them in
print would be an error.

## 1. Mechanism-by-mechanism verdicts

### 1.1 Conventions, truncation, shift equivalence
Anchored [Er77c] vs unanchored [ErGr80], truncation `a<n` essential
(untruncated contains `n+p`), EES `a_k<k^{2+o(1)}` proved /
`a_k≪k log k` conjectured: **documented** [1].
Shift `U(n+1)={1}∪(1+B(n))`, weight difference in `(0,1/2]`, divergence
equivalence across conventions: **standard corollary** (one-paragraph;
no external statement found in this audit or in `literature.md`, but
elementary enough that priority language is unwarranted).

### 1.2 Rough-forced reduction, proper/rough split
`a` rough iff `P^-(n-a)>a`; every rough `a` is selected in both
conventions; `f(n)=Σ_{a<n}1_{P^-(n-a)>a}/a ≤ S(n)`; `f→ ∞` pointwise
would suffice, known on average only, pointwise unclear:
**documented** — Chojecki, via Bloom [1] and forum thread [6];
Chojecki's ulam.ai note (v1 linked in thread; v2 discussed there)
is the originating source. Limitation: this audit retrieved Bloom +
thread summaries, not the v2 PDF full text (search for the v2 filename
returned no direct hit), so "not in Chojecki v2" assertions below rest
on `literature.md`'s reading (dyadic strategy + conjecture, pointwise
step not proved) and are correspondingly weaker.
Li's `L(n)` is identically `f(n)` ("self-rough lower construction")
[3, (1.5)]: average/density-one divergence of `f` is **documented**
with sharp constant `e^{-γ}`; re-deriving it is duplication.

### 1.3 Primorial prefix, first escape, window through `2q` (PR #43 core, part 1)
Least omitted prime `q`; `2≤a<q` killed by anchor; `q` survives;
prefix weight 1 iff primorial through `D` divides `n`; `D=O(log n)`;
even `n`: survivors through `2q` exactly `1` and primes in `[q,2q]`
not dividing `n`; `2q+1` boundary condition `q∤n-1`:
**standard corollary**. Least-prime-not-dividing-`n` itself is
documented (OEIS A053669, `a(n)≪log n`) [7]; the window exactness is a
short gcd-difference argument. No exact statement found externally,
but it does not clear the bar for a novelty claim — label it
"elementary, apparently unrecorded" at most.

### 1.4 CRT arbitrary rough/proper split, selection fixed (PR #43 core, part 2)
For odd prime `q`, primes `q=p_0<…<p_k<2q`, **every** subset `T` of
`{1,…,k}` is realized as exactly the proper indices among `p_1,…,p_k`,
with selection through `2q` fixed (`1` and all `p_i`), for infinitely
many even `n` with least omitted prime `q`, via residues
`n≡0 (p<q)`, `n≡p_{j+1}-p_j` or `1 (mod p_j)`, `n≡1 (mod p_k)`:
**search-negative potentially novel** (exact formulation).
Ingredients are documented/standard: CRT residue prescription in
general; Li §10 CRT far-rough families for the *extremal* problem
(prescribe residues `ρ_q`, attach distinct large prime `Q_k` per
retained element, modulus `≥exp(cM)`, explicitly no limsup
consequence) [3, Prop. 10.1, Remark 10.2]. Li's construction does
**not** fix a greedy selection nor prescribe a rough/proper split of
selected terms; Chojecki's split is a definition/reduction, not a
prescription theorem [1][6]. Consequence drawn locally — no positive
fraction of window weight is necessarily rough — is likewise not found
externally. This is a mechanism-kill (local rough replacement false),
not progress toward divergence; claim exactly that scope.

### 1.5 Selberg shell tail, middle-band reduction
Any pairwise-coprime selection: dyadic shell `(A,2A]` costs
`O(1/log A)` (Selberg weights, `z=A^{1/5}`, error `O(z^4)`); tail
`a≥n^θ` is `O_θ(1)`; negative answer reduces to bounding middle band
`Y<a<√n` along primorial starts: **standard corollary** of the
documented Selberg upper-bound sieve (Li cites Halberstam–Richert
Ch. 2 as the standard reference and uses the same shell bound,
Lemma 2.3 / Cor. 8.3 fixed-power tails) [3]. The primorial
middle-band *reduction* adds only §1.3. No priority claim for the
corollary (Escape.md already says this).

### 1.6 θ-rough supply, linear sieve sharp constants, Buchstab
`θ`-rough targets in `[X,2X)`: lower supply
`[2 log((1-θ)/θ)-o(1)] X/log X` from `f(s)=2e^γ log(s-1)/s`
(`2≤s≤4`), blocker capacity from `F(s)=2e^γ/s` (`1<s≤3`), `f(s)=0`
for `s≤2`; Buchstab `Φ(x,y)∼ω(u)x/log y`, `ω(u)=1/u` on `[1,2]`,
`ω→e^{-γ}`: **documented** [3, §2: Buchstab–de Bruijn (2.2),
Rosser–Iwaniec linear sieve via Iwaniec–Kowalski Thm 11.13;
4: Tao 254A Supplement 5, eqs. (6)–(13), `F+f=2e^γ ω`;
5: Fan, Buchstab 1937 / de Bruijn 1950 history].
Rough shell at `u=1<2` below sifting limit: standard corollary.

### 1.7 Shell deficit (SD), κ=1/2 cancellation, inactive-prime mass (PR #46 core, part 1)
`W_X + C_X(κ) ≥ [log((1-κ)/κ) + Σ_{p∈U_X} 1/(p(1-log p/log X)) - o(1)]/log X`
for `1/3<θ<κ<1/2`, where `U_X` = inactive band primes
(`a(p)+p≥2X`), `C_X(κ)` = collision mass with witness `p>X^κ`;
baseline `>0` iff `κ<1/2`, exactly zero at `κ=1/2` (supply and
blocker capacity leading constants identical); dyadic sum gives
`W + Σ_X C_X(κ) ≥ c log log n - O(log log log n)`:
**search-negative potentially novel** (exact identity/combination).
Every input is documented (§1.6, Mertens, cover identity (1) is
bookkeeping), and the algebra is forced once the cover identity is
written — so this is at most a new *assembly*, not a new sieve input.
No source found states a greedy shell-deficit with inactive-prime
missing-mass term or identifies `κ=1/2` exponent cancellation as the
obstruction. Nearest documented neighbours: Li's linear-sieve barrier
at constant 2 for the extremal upper bound [3, (1.12), §5–6] — same
constants, different statement (upper bound on `M(n)`, no greedy
cover, no `U_X`). Do not claim "sharp cancellation is new in sieve
theory"; claim only the greedy-cover formulation, pending a fuller
bibliographic search (MathSciNet/zbMATH not covered here).

### 1.8 Owner, gap, load lemma, regular charging
Unique owner `a(p)` per prime, gap `d≥a(p)+p` for blocked `d`,
load `≤C_θ/[p log(2+X/p)]` per shell, regular witnesses
`o(log log n)` via height `∏_{p|n-a}p≤n` and multiplicity counting:
**standard corollary** in ingredients; nearest documented analogues
are Li's first-hit certificate `g_p(n)=min{d:P^-(n-d)=p}`,
`M(n)≤1+Σ_p 1/g_p(n)` [3, §7] and divisor-budget replacement
`ρ(a)=Σ_{p|a}1/p` [3, §8] — both extremal upper-bound tools, not
greedy owner charging. The owner/gap formalism itself is elementary;
no novelty claim beyond §1.9's use of it.

### 1.9 E1/E2/E3 exceptional trichotomy (PR #46 core, part 2)
On bounded-`W` sequences, all but `o(log log n)` of the §1.7
collision mass must come from E1 short quotient (`p>X^{1-δ}`),
E2 delayed acquisition (`a>Cp`), or E3 owner multiplicity
(`>J` prime factors `q>L^θ` with `a≤Cq`); hence some class carries
`≥(c/3) log log n` infinitely often; exceptional mass `o(log log n)`
uniformly on `{W≤C}` would imply `W→∞`:
**search-negative potentially novel** (taxonomy + forcing statement).
Components are standard (short-quotient intervals, height/multiplicity
bounds); no source found classifies greedy blocking witnesses this
way or states the bounded-`W` forcing corollary. This is a reduction,
not a resolution: the exceptional bound (NL) is open and false in the
local owner relaxation (§1.11), so novelty, if any, is in the exact
gate formulation. Label conditional/written, not Lean-certified
(positive.md already does).

### 1.10 Primorial middle band: computation + early-blocker obstruction
Middle weight at primorials grows `Y=7..41` (`0.168→1.173`,
forced-rough `0.911` at `Y=41`); primorial beats tested
multiples/random CRT; early-owned blockers (`b≤Y^C`) provably cannot
cover shell `(n^{1/4},2n^{1/4}]`, intermediate owners must supply
mid-prime mass: computation **documented as local finite evidence
only** (no external duplicate found; finite data is not a theorem and
earns no novelty label); early-blocker obstruction is a
**standard corollary** assembly (linear-sieve fundamental lemma +
Selberg progression bound + height), exact statement
search-negative but not claimed novel. Primorial divergence is not
proved; no bounded sequence found — both already labelled as such
locally. Note the heuristic shell weight `≈0.36/log A` forced-rough
is consistent with documented Buchstab/Mertens densities [3][5], not
a new constant.

### 1.11 Global CRT compression / local relaxation barrier
Abstract owner schedules (unique labels + height + activation +
bounded owner cost) saturate slabs, but an actual saturated slab
forces CRT modulus `Q_k` with `log Q_k≫log n` and residue exactly
`n`; local charging alone cannot prove NL; common-integer
congruences `a(p)≡n (mod p)` + greedy causality are essential:
**search-negative potentially novel** as formulated for the greedy
schedule. Documented analogue: Li §10 — CRT realization forces
exponential modulus and gives no quantitative `n` relation [3,
Remark 10.2]. That is the same *shape* (CRT height kills naive
constructions) in the extremal setting; the greedy-slab compression
statement and relaxation-saturation example were not found externally.
Claim the formulation, credit Li §10 as nearest prior art.

### 1.12 Li sandwich transfer to #460
`f(n)=L(n)≤S(n)≤M(n)`; average/almost-all `(e^{-γ}+o(1))log log n`
for `S`; proper-only bounded mean hence finite liminf; pointwise
`S(n)≤(2+ε)log log n+O_ε(1)`: **standard corollary** of Li [2][3]
(greedy differences are a pairwise-coprime set). Li cites #460 only
as a related entry [3, §12]; the sandwich itself is not stated there,
but it is a one-line transfer — no novelty claim. Exceptional sets
(`≪N/log log N`, `≪N log log log N/log log N`) are far too large to
exclude a sparse bounded subsequence: documented limitation [3,
Thms 1.3–1.4].

## 2. What may / may not be claimed in public

May claim (with labels): written reductions §1.4, §1.7, §1.9, §1.11
as "apparently unrecorded formulations, ingredients standard,
bibliographic search bounded as in §4"; Lean core exactly as
certified in SYNTHESIS.md (PURE items only; SD/E1-E3/CRT prescription
are **not** Lean-certified).
May not claim: novelty/priority for rough reduction, average or
density-one divergence, proper-only nondivergence, shell tail,
primorial prefix, sieve constants, CRT in general; any resolution of
pointwise divergence or liminf; "novel" without the search-negative
qualifier.

## 3. QA controls (this audit)

Independent replay script (not the repo checkers), run under both
`python3` and `python3 -O`, PASS:
- Positive: all 24 CRT masks for `q∈{3,5,7,11,13}` — constructed `n`
  from Escape.md residues, verified selection through `2q` is exactly
  `{1}∪{p_i}` and proper set equals prescribed `T`.
- Falsifier: `n=10`, offset 7 blocked (`gcd(n-7,n-1)=3`, `q=3|n-1`),
  matching the `2q+1` boundary clause; an earlier draft of this
  checker asserted the wrong gcd partner and failed — corrected to
  offset 1's mark, on the record.
- Boundary: odd `n=5` anchored selection `[1,2,4]` (even-`n` window
  extension fails); `κ∈{0.4,0.49,0.5,0.51}` baseline
  `log((1-κ)/κ)` signs `+,+,0,-`; integral
  `∫_θ^κ du/(u(1-u)) = log(κ/(1-κ))+log((1-θ)/θ)` numeric at
  `θ=0.4,κ=0.45` agrees to `<1e-6`.
- Shift: `U(n+1)={1}∪(1+B(n))` verified `n=2..79` by brute scan.
These verify the *statements* audited, not their priority.

## 4. Search record and limits

Queries run (web search, 2026-12-11): erdosproblems 460 greedy/rough/
Chojecki; arXiv 2606.17955 Li #1210; Chojecki ulam.ai v2;
Erdős–Graham 1980 greedy; Selberg upper sieve / linear sieve
`f(s),F(s)`; Buchstab `ω(u)` rough counts; CRT prescription greedy
coprime; `"P^-(n-a)>a"` / self-rough; least prime not dividing `n`
first escape `2q`; `"log((1-kappa)/kappa)"` shell deficit; greedy
owner/delayed acquisition/multiplicity; primorial middle band
`√n`; `"erdos-460-v2.pdf"`. Primary texts opened: Bloom #460 page +
thread, Li arXiv HTML full text (§§1,2,7,8,9,10,12 checked by find
for `460`, `CRT`, `first-hit`, `kappa`).
Limits: no MathSciNet/zbMATH, no Chojecki v2 full text, ErGr80 p.91
not read in original, Li Lean not replayed. Search-negative verdicts
are bounded by this record.

## 5. Sources (exact URLs)

[1] T. F. Bloom, Erdős Problem #460,
https://www.erdosproblems.com/latex/460
[2] E. Li, arXiv:2606.17955 (v1 16 Jun 2026, v2 15 Aug 2026),
https://arxiv.org/abs/2606.17955v1
[3] E. Li, full text, https://arxiv.org/html/2606.17955
(Thms 1.1/1.3/1.4, (1.5)–(1.7), (1.12), §2 sieve inputs, §7 first-hit,
§8 divisor budget, §10 CRT Prop. 10.1/Remark 10.2, §12 #460 citation)
[4] T. Tao, 254A Supplement 5: linear sieve and Chen's theorem
(mirror retrieved), https://readpipe.org/posts/ef8b11af-6498-43b4-bed9-0fd30a456af7
(eqs. (6)–(13): `F(s)=2e^γ/s`, `f(s)=2e^γ log(s-1)/s`, `f=0` for `s≤2`)
[5] K. Fan, Numerically explicit estimates for rough numbers,
https://arxiv.org/pdf/2306.03347 (Buchstab 1937, de Bruijn 1950,
`Φ(x,y)∼ω(u)x/log y`)
[6] Erdős Problems forum thread 460,
https://www.erdosproblems.com/forum/thread/460
(Chojecki reduction sketch, ulam.ai note link, convention example)
[7] OEIS A053669, least prime not dividing n,
https://oeis.org/A053669
[8] P. Erdős, Problems and results on combinatorial number theory III
(1977), scan https://users.renyi.hu/~p_erdos/1977-27.pdf (via
`literature.md`; displays partly illegible, quoted at Bloom's precision)
Local: `~/workspace/erdos460-resolve/{SYNTHESIS,positive,literature,Escape,negative}.md`.
