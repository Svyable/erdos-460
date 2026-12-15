# Erdős 460 — literature and conventions audit

Date of audit: 2026-12-11 (CST). Scope: original sources, Chojecki rough
reduction, Eric Li arXiv:2606.17955, Eggleton–Erdős–Selfridge `a_k` bounds,
recent claims/repos, Palomar / Formal Conjectures status. Question put to the
audit: does any known theorem resolve pointwise divergence of the truncated
greedy sum, or a bounded subsequence (finite liminf), and what is the
strongest usable lemma / duplication risk?

## Verdict

**No known theorem resolves either side for the truncated problem.**
As of this audit:

- Pointwise divergence `S(n) → ∞` (either convention, sum over `0 < a < n`)
  is **open**. Bloom's page states it as a question and says of the rough
  sufficient condition that "it is unclear whether `f(n) → ∞` for all `n`"
  [1][2].
- A bounded subsequence (`liminf S(n) < ∞`) is likewise **not known**; it is
  exactly the negation of divergence, so the two are one open gate.
- What *is* known is average / almost-all divergence with sharp constant,
  a pointwise *upper* bound, and (for the proper-only subsidiary sum) a
  bounded liminf. The strongest usable external input is Li's sandwich
  (below): it gives average and density-one asymptotics for the greedy sum
  itself, but its exceptional set is far too large to exclude a sparse
  bounded subsequence.
- Every "solution" found in search either (a) drops the truncation `a < n`,
  in which case divergence is trivial via `a = n + p`, or (b) is the
  Chojecki reduction to the rough sum, which is a reduction, not a proof,
  or (c) is local/unregistered work (Svyable repo) on the proper-only part.

## 1. Conventions: anchored vs unanchored, truncation essential

### 1.1 The two original statements

**[Er77c] (anchored, `a_0 = 0`).** P. Erdős, *Problems and results on
combinatorial number theory. III*, Lecture Notes in Math. 626 (1977),
43–72, pp. 64–65 [3]. Transcription of the passage (OCR of the Rényi scan is
garbled in the displays; wording below follows Bloom's reading [1], which a
forum commenter independently confirmed against p. 22 of the PDF [2]):

> "Eggleton, Selfridge and I are writing a long paper on somewhat
> unconventional problems in number theory… Let `a_0 = 0`, `a_1 = 1`,
> `a_k` is the smallest integer [greater than `a_{k-1}`] for which
> `(n - a_k, n - a_i) = 1` for all `0 ≤ i < k`. Put
> `g(n) = Σ_{a_i < n} 1/a_i` [display (9), partly illegible in scan].
> We conjecture `g(n) → ∞` as `n → ∞`. This is probably very difficult.
> We can only prove `a_k < k^{2+ε}` for `k > (log n)^C`, `C = C(ε)`, but
> perhaps `a_k < C' k log k` [display (10)]…"

Caveat: the scan's OCR renders the index range as `0 < i < k`; Bloom reads
`0 ≤ i < k` and the material consequence he draws — `(a_k, n) = 1` for all
`k ≥ 1`, since the `i = 0` term is `gcd(n - a_k, n) = gcd(a_k, n)` — is the
anchored convention used everywhere downstream. If `i = 0` were excluded,
`a_0 = 0` would be inert and the two sources would coincide, which neither
Bloom nor the subsequent discussion treats as the case. We follow Bloom.

**[ErGr80] (unanchored, `a_0 = n`).** P. Erdős and R. Graham, *Old and new
problems and results in combinatorial number theory*, Monographies de
l'Enseignement Mathématique 28 (1980), p. 91 (page per [4]). Same greedy
rule but `a_0 = n` and the coprimality range is `1 ≤ i < k`, so **no**
condition `gcd(a_k, n) = 1` is imposed. Note `a_0 = n` is a dummy: it is
not a predecessor term (`a_1 = 1 < n`), and including `i = 0` would demand
`gcd(n - a_k, 0) = |n - a_k| = 1`, which is not intended. The entire
difference between the conventions is the anchor condition `gcd(a, n) = 1`.

Bloom's exact modern statement [1]:

> Let `a_0 = 0` and `a_1 = 1`, and in general define `a_k` to be the least
> integer `> a_{k-1}` for which `(n - a_k, n - a_i) = 1` for all
> `0 ≤ i < k`. Does `Σ_{0 < a_i < n} 1/a_i → ∞` as `n → ∞`? What about if
> we restrict the sum to those `i` such that `n - a_j` is divisible by some
> prime `≤ a_j`, or the complement of such `i`?

Example separating the conventions (forum, [2]): at `n = 6` the anchored
sequence begins `0, 1, 5` (truncated sum `1 + 1/5 = 1.2`), the unanchored
begins `6, 1, 2` (then `3, 5`; truncated sum `1 + 1/2 + 1/3 + 1/5 ≈ 2.03`).

**Shift equivalence (local, elementary; no external source found).**
The conventions differ pointwise but not asymptotically: the unanchored
selected offsets at `n+1` are exactly `{1} ∪ (1 + B(n))` where `B(n)` is the
anchored selected set at `n` (first offset `1` contributes difference `n`,
which reimposes the anchor `gcd(b, n) = 1` on the shifted remainder).
Hence `0 < S_U(n+1) - S_B(n) = 1 - Σ_{b ∈ B(n)} 1/(b(b+1)) ≤ 1/2`, so
divergence in one convention is equivalent to divergence in the other.
This is proved in the local note `Escape.md` in this directory; searches
for an external statement of the shift found none, so treat novelty as
unverified but duplication risk as low-impact either way (it is a
one-paragraph observation, and both conventions are already handled
together in the local repo via an `includeZero` flag).

### 1.2 Truncation `a < n` is essential

Neither original source restricts the sum to `a_k < n` explicitly; Bloom
notes it was "perhaps implicitly intended" [1]. Without it the question is
trivial (for `n ≥ 3`): for every prime `p > n`, `a = n + p` must occur in
the greedy sequence — every earlier difference `n - a_i` lies in `(-p, p)`
and is nonzero (`a = n` itself is blocked in both conventions for
`n ≥ 3`), so none is divisible by `p` and `gcd(-p, n - a_i) = 1` — and
`Σ_p 1/(n+p)` diverges. Bloom attributes this
observation to Svyable using ChatGPT [1]. Consequently:

- Any claimed proof whose engine is "contains `n + p` for all large primes
  `p`" solves only the untruncated (trivial) reading. This includes the
  January 2026 note *A Robust Solution to Erdős Problem #460* [5], whose
  abstract defines `S(n) = Σ_{i≥1} 1/a_i` with **no** `a_i < n` restriction
  and proves `S(n) = +∞` for `n ≥ 3` by exactly this prime embedding. It is
  correct for the literal untruncated ErGr80 text and does not touch the
  truncated problem. The same applies to the Reddit claim discussed in the
  forum thread [2] and to the Aristotle Lean snippet posted there (it proves
  divergence of `Σ_p 1/p` and negates a sequence-existence statement; it
  does not prove the truncated divergence).
- Boundary variants `a ≤ n` vs `a < n` differ by at most the single term
  `1/n` (offset `a = n` has difference `0`, admissible only if the
  convention allows it — in the anchored scan `gcd(0, n) = n > 1` blocks it;
  in the unanchored scan it is blocked by `a_1 = 1` unless `n = 2`). This
  is immaterial for divergence. The strict cutoff `1 ≤ a < n` is the safe
  pin.

### 1.3 The promised Eggleton–Erdős–Selfridge paper

Both sources cite a forthcoming EES paper; Bloom: "I cannot find a
candidate paper of theirs with this problem in, and hence the motivation
behind this problem, and what the precise problem intended was, is
unclear" [1]. This audit also found none: the EES papers that exist
(e.g. *Computation of sequences maximizing least common multiples*, Proc.
Fifth Manitoba Conf. 1975 [6]; *The powers that be*, Amer. Math. Monthly
1976) concern LCM-maximizing sets, not this greedy sequence. So there is
no EES proof of anything about `S(n)` to cite; the only EES-attributed
results are the `a_k` bounds reported in [Er77c] itself (§4).

## 2. Chojecki's rough reduction `f(n)`

Przemek Chojecki (forum comments, Jan 2026; note at ulam.ai, v2) observed
that the **rough** part of the sum is forced and history-free [1][2].
Define, for `1 ≤ a < n`, `a` rough if `P^-(n-a) > a` (least prime factor of
`n-a` exceeds `a`, with `P^-(1) = ∞`), proper otherwise. If `a` is rough
and `a' < a`, any common prime divisor of `n-a` and `n-a'` divides
`a - a' ≤ a`, contradicting roughness; also `gcd(n-a, n) = gcd(n-a, a)`
has no prime factor `≤ a` dividing `n-a`, so the anchor is automatic.
Hence every rough `a` is admissible whenever reached, greedy cannot skip
it, and in **both** conventions the rough subsum is exactly

```
f(n) = Σ_{a < n} 1_{P^-(n-a) > a} · 1/a .
```

Therefore `f(n) → ∞` pointwise would prove the full divergence. Bloom:
"Standard estimates on rough numbers show that `(1/N) Σ_{n≤N} f(n) ≫
log log N`, so `f(n)` does diverge on average, but it is unclear whether
`f(n) → ∞` for all `n`" [1]. The AI-contributions wiki records Chojecki's
contribution (with GPT-5.2, 13 Jan 2026) as "Reduction to a simpler
problem", partial progress, problem still open, formal status
unformalized [7][8]. Forum posts by Chojecki indicate v2 of his note
discusses a dyadic strategy and a conjecture that would imply pointwise
divergence — i.e. by his own account the pointwise step is **not** proved
there [9]. Note `f(n) → ∞` is sufficient, not necessary: the proper part
could in principle diverge on a sequence where `f` stays bounded, though
§3 shows the proper part has bounded mean, so that would require a very
exceptional sequence.

Terminology warning: "rough/proper" here is relative to the offset `a`.
The original subsidiary questions split by whether `n - a_j` has a prime
divisor `≤ a_j` — that is exactly proper (divisible) vs rough (complement),
so `f` is the complementary subsum and the proper sum `P(n) = S(n) - f(n)`
is the restricted subsum.

## 3. Eric Li, arXiv:2606.17955 — average/extremal, not pointwise

E. Li, *An Average-Order Theorem for a Shifted Pairwise-Coprime Extremal
Problem*, arXiv:2606.17955v1 16 Jun 2026, v2 15 Aug 2026 [10][11]. This is
about Erdős Problem **#1210** (extremal), with #460 cited only as a related
entry (§12 of the paper) [11]. Exact statements:

- `M(n) = sup { Σ_{a∈A} 1/(n-a) : A ⊂ [1,n), A pairwise coprime }`.
  Erdős asked whether `M(n) ≤ Σ_{p<n} 1/p + O(1)` uniformly.
- **Theorem 1.1 (average order):** `Σ_{n≤N} M(n) = e^{-γ} N log log N + O(N)`.
- With `L(n) = Σ_{1≤d<n, P^-(n-d)>d} 1/d` (which is exactly Chojecki's
  `f(n)`) and an upper model `U(n)`, `L(n) ≤ M(n) ≤ C + U(n)` pointwise,
  and both `Σ_{n≤N} L(n)` and `Σ_{n≤N} U(n)` equal
  `e^{-γ} N log log N + O(N)`. Li explicitly warns: "Theorem 1.1 is not a
  proof of the pointwise Erdős inequality."
- **Theorem 1.3:** for almost all `n`, `M(n) = L(n) + o(log log n)`, with
  `#{n ≤ N : M(n) - L(n) > η log log n} ≪_η N / log log N`.
- **Theorem 1.4 (almost-all normal order):** for almost all `n`,
  `M(n) = (e^{-γ} + o(1)) log log n`, with exceptional set
  `≪ N log log log N / log log N` at relative scale `η`.
- **Pointwise upper bound (1.12):** for every `ε > 0` and every `n`,
  `M(n) ≤ (2+ε) log log n + O_ε(1)`; constant `2` is a linear-sieve
  barrier.
- Remaining obstructions named: shifted-prime second moment for
  `d > √(2N)`, finite-`u` rough correlations in the intermediate tail;
  full untruncated variance and the pointwise inequality remain open.
  §10 CRT constructions are explicitly stated to give **no** limsup
  consequence (modulus enormous vs `M`).
- Formalization: the paper claims its forty named environments are
  formalized in Lean (repo `ericlisg/erdos1210partial-lean`, cited as [5]
  in the paper) [11]. This audit did not replay that Lean.

**Transfer to #460 (the sandwich).** The greedy selected differences
`{n - a : a selected, a < n}` form a pairwise coprime subset of `[1, n)`,
and `S(n) = Σ 1/a = Σ_{m} 1/(n-m)` over that set. Hence in both
conventions

```
f(n) = L(n)  ≤  S(n)  ≤  M(n),        0 ≤ P(n) = S(n) - f(n) ≤ M(n) - L(n).
```

Consequences that *do* follow from Li (and are the strongest usable
external lemmas):

1. `Σ_{n≤N} S(n) = e^{-γ} N log log N + O(N)`; `S(n) = (e^{-γ}+o(1))
   log log n` for almost all `n` (density-one divergence, sharp constant).
2. `Σ_{n≤N} P(n) = O(N)`, so the proper-only sum has bounded mean and
   therefore `liminf P(n) < ∞`: the proper restricted subsum does **not**
   tend to infinity. (This is the negative answer to the first subsidiary
   question, up to the usual caveat that Li's is a 2026 preprint.)
3. Pointwise `S(n) ≤ (2+ε) log log n + O_ε(1)`.

What does **not** follow: any pointwise lower bound beyond the trivial
`S(n) ≥ 1` (anchored; `≥ 3/2` for odd `n`, and unanchored for `n > 2`,
since `a = 1, 2` are always selected there). The exceptional sets in
Theorems 1.3–1.4 have size `≫` any sparse sequence, so a bounded
subsequence `S(n_k) ≤ C` is fully consistent with Li. Li's results are
about the extremal `M`, and the greedy `S` inherits them only through the
sandwich; nothing in the paper addresses greedy dynamics or liminf.

Duplication note: because `L(n) = f(n)` identically, any "average/density
divergence of the rough sum" result is already in Li (with sharp
constant); re-deriving it is duplication unless the point is an elementary
or Lean-certified route. The local repo's density-one rough divergence
note acknowledges antecedents of this kind.

## 4. Eggleton–Erdős–Selfridge `a_k` bounds

As reported in [Er77c] pp. 64–65 [3] and summarized by Bloom [1]:

- Proved (attributed to EES work): `a_k < k^{2+o(1)}` for `k` large enough
  depending on `n`; in the original's more precise form, for each `ε > 0`,
  `a_k < k^{2+ε}` for `k > (log n)^{C(ε)}` (quantifiers partly illegible
  in the scan; do not quote sharper than Bloom without reading the page
  image).
- Conjectured: `a_k ≪ k log k` (original display (10) has extra threshold
  conditions, possibly `k > exp((log k)^{1/2})` for the implication to
  (9); again, scan-limited).

Usefulness for divergence: **none as stated.** `a_k ≤ k^{2+ε}` gives
`1/a_k ≥ k^{-2-ε}`, a convergent lower bound — it does not even show the
truncated sum is large. The conjectured `a_k ≪ k log k`, *if* it held
uniformly in the range `a_k < n` with usable thresholds, would give
`≫ n/log n` terms and a harmonic-type lower bound `≫ log n`, settling
divergence — which is presumably why EES conjectured it alongside (9).
But it is a conjecture, no proof or improvement was found in this audit,
and the threshold dependence on `n` in the proved bound is exactly where
a naive application would break. No later paper improving the `a_k` bound
for this sequence was located; searches return only Bloom's summary and
derivative pages [1][4].

## 5. Recent claims, repos, Palomar / Formal Conjectures status

- **erdosproblems.com/460**: statement as in §1.1, no proof claims
  submitted (proof-claims page empty as crawled) [1][12]. Secondary
  trackers (SciNet, qed.bot, DiscoverIA/teorth wiki snapshot) all record
  #460 as open, unformalized, with Chojecki's reduction as the only
  partial-progress entry [4][7][8].
- **Formal Conjectures**: no `460.lean` found. A local clone
  (`~/workspace/formal-conjectures-verify`) has `459.lean` and `461.lean`
  but no `460.lean`; web search for a Formal Conjectures #460 statement
  returned nothing. So there is currently **no upstream fc statement to
  match** — any Lean work must pin its own statement (anchored vs
  unanchored, strict `a < n`) and cannot claim fc alignment.
- **Palomar**: search for a Palomar registry entry for #460 returned no
  entry. The local repo `Svyable/erdos-460` (main at `0cb60bb` when
  checked) describes itself as "not a registered result", with a
  proper-only nondivergence candidate built on Li's formalization
  (prefix mean `O(N)` for the proper sum in both conventions, hence a
  bounded subsequence for `P(n)`), plus written-only oscillation /
  zero-liminf / limiting-law notes for the proper part, explicitly
  stating the full truncated and rough pointwise questions remain open.
  That is consistent with §3 above: the proper-only negative answer is
  already implied by Li's average theorem, so the local contribution is
  the Lean bridge/corollary, not new analytic priority — the repo README
  says as much ("No analytic priority … asserted", "Prior-art checking
  for the exact corollary remains incomplete").
- **Other claims found**: the untruncated prime-embedding note [5]
  (trivial reading, §1.2); Chojecki v1/v2 reduction notes [2][9]
  (reduction + conjectural dyadic route, not a proof); forum Aristotle
  snippet (prime reciprocals only) [2]; finite computations (e.g. block
  minima of `S(n)` rising slowly, primorial values) — consistent with
  divergence, not evidence of proof. No claim of a bounded subsequence
  for `S` or `f` was found anywhere.

## 6. Strongest usable lemma and duplication map

**Strongest usable external lemma:** Li's sandwich input —
`Σ_{n≤N} L(n) = Σ_{n≤N} M(n) + O(N) = e^{-γ} N log log N + O(N)` with
`L = f ≤ S ≤ M` — yielding average/almost-all asymptotics for `S`,
bounded mean (hence finite liminf) for the proper part, and the pointwise
upper bound `S(n) ≤ (2+ε) log log n + O_ε(1)`. Anything pointwise-lower
must go beyond Li; his named obstructions (shifted-prime second moment
`d > √(2N)`, finite-`u` rough correlations) are for variance/upper-edge,
and a liminf lower bound faces the dual problem: excluding exceptional
`n` where rough mass in every dyadic shell is simultaneously suppressed
(primorial starts kill only `O(log n)` initial offsets, so the missing
lemma is a uniform lower bound on selected/rough weight in a middle band,
e.g. `log n ≪ a ≪ √n`, along worst-case `n`).

**Duplication risks, in order:**

1. Average or density-one divergence of `f`/`S` — already Li, sharp
   constant. Only elementary/Lean re-derivation is non-duplicative.
2. Proper-only bounded liminf — immediate corollary of Li's two average
   formulas; local Lean version exists in `Svyable/erdos-460`.
3. Rough-forced reduction `f ≤ S` — Chojecki, Jan 2026, public.
4. Untruncated divergence via `n + p` — trivial, multiple public notes.
5. Anchored/unanchored shift equivalence — no external source found;
   elementary; low value but also low duplication risk.
6. `a_k < k^{2+o(1)}` — EES via [Er77c]; useless for divergence as shown
   in §4; do not present as progress toward `S(n) → ∞`.

**Bottom line for the attack:** the open gate is exactly
`liminf_{n→∞} S(n) = ∞` vs `< ∞` (equivalently for `f` on the sufficient
side). No known theorem, claim, repo, or registry entry resolves it;
the strongest known results are average/almost-all (Li) plus proper-only
nondivergence. A resolution either way would be new mathematics, and a
Lean formalization would currently have no Formal Conjectures statement
to byte-match and no Palomar entry to supersede.

## Sources

[1] T. F. Bloom, Erdős Problem #460, https://www.erdosproblems.com/latex/460
(statement, conventions, Chojecki `f(n)`, average divergence, open status).
[2] Erdős Problems forum thread 460, https://www.erdosproblems.com/forum/thread/460
(convention example `n=6`, Chojecki reduction sketch, Aristotle snippet,
Er77c page confirmation).
[3] P. Erdős, *Problems and results on combinatorial number theory. III*,
LNM 626 (1977) 43–72, scan: https://users.renyi.hu/~p_erdos/1977-27.pdf
(pp. 64–65: anchored definition, conjecture (9), `a_k` bounds).
[4] SciNet, Erdős #460 entry, https://api.scinet.pub/p/1e833fbd-7a37-4db1-9f21-ca37984b360f
(page numbers Er77c p.64 / ErGr80 p.91, open status; secondary).
[5] S. H. Benson, *A Robust Solution to Erdős Problem #460* (Jan 2026),
http://erdos460.lovable.app/Erdos_460_SHB_011226.pdf (untruncated reading;
prime embedding `a = n+q`).
[6] R. B. Eggleton, P. Erdős, J. L. Selfridge, *Computation of sequences
maximizing least common multiples* (1975),
https://static.renyi.hu/~p_erdos/1976-06.pdf (different problem; no #460
content).
[7] DiscoverIA, Erdős #460 Chojecki entry,
https://discoveria.ai/entry/erdos-460-gpt-5-2-1d (wiki classification:
reduction, partial, open, unformalized).
[8] qed.bot, Erdős 460, https://qed.bot/s/erdos-460 (open, no formal
statement/proof attached, as of 6 Dec 2026).
[9] Przemek Chojecki forum posts, https://www.erdosproblems.com/forum/user/Przemek?all_posts=1
(v2 note: dyadic strategy + conjecture implying pointwise divergence;
full note linked in thread as ulam.ai/research/erdos-460-v2.pdf).
[10] E. Li, arXiv:2606.17955 abstract page, https://arxiv.org/abs/2606.17955v1
(v1 16 Jun 2026; v2 15 Aug 2026).
[11] E. Li, arXiv:2606.17955 HTML full text, https://arxiv.org/html/2606.17955
(Theorems 1.1, 1.3, 1.4, bound (1.12), §10 CRT remark, §12 history,
§1.1 Lean claim).
[12] Erdős Problems #460 proof-claims page,
https://www.erdosproblems.com/forum/thread/460/proof-claims (no claims).

Local files consulted: `~/workspace/erdos460-resolve/Escape.md` (shift
equivalence, primorial prefix, sieve tail — written argument),
`~/workspace/erdos-cook/erdos-460/README.md` and `research/` notes
(proper-only candidate, status labels), `~/workspace/erdos-cook/460-PARKED-STATE.md`,
local Formal Conjectures clone listing (no `460.lean`).

Audit limits: ErGr80 p. 91 was not read in the original scan (statement
taken from Bloom [1] + page number from [4]); Er77c displays (9)–(10) are
partly illegible in the Rényi scan OCR, so exact thresholds in the `a_k`
bounds are quoted only at Bloom's precision; Li's Lean formalization and
the Svyable repo's CI claims were not replayed; Palomar/fc absence is a
bounded search result, not a proof of nonexistence. Two search results
during this audit contained injected agent instructions; they were
ignored and no link from them was followed.
