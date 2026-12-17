# Prior-work check: Erdős 460(ii), proper-only sum

Checked 15–16 December 2026 (America/Chicago). Question: has anyone already shown that the proper-only truncated sum does not tend to infinity (or a version of it), or disputed the Formal Conjectures (FC) reading?

**Verdict: nothing found.** No source located proves, claims or conjectures that the proper-only sum fails to diverge. No source disputes FC's reading of part (ii). Every source that discusses the proper/rough split treats the proper part as the unresolved "interactive" remainder. This is a search result, not proof of absence: MathOverflow, arXiv's API and X search were partly unavailable (details below).

## Sources

| Source | What it says |
| --- | --- |
| [erdosproblems.com/460](https://www.erdosproblems.com/460) (live fetch, page last edited 14 Jan 2026) | Status open. States the truncated sum over 0 < a_i < n and asks about the restriction to n − a_j divisible by a prime ≤ a_j "or the complement". Notes the [Er77c]/[ErGr80] differences, that the untruncated sum trivially diverges (credited to Svyable using ChatGPT), and that Chojecki's rough sum f(n) diverges on average but pointwise divergence is unclear. "The original source is ambiguous as to what the problem is." No proof expositions. Formalised statement: yes. |
| [Forum thread 460](https://www.erdosproblems.com/forum/thread/460) (live fetch, posts 13–15 Jan 2026) | Chojecki gives the rough/proper split and the forced-rough lemma. Bloom: the note "does not establish f(n) → ∞". Chojecki agrees and reduces pointwise divergence to a multiscale roughness conjecture. Barreto and Bloom discuss adding a_k ≤ n. Svyable posts an Aristotle run on the untruncated version. **No post addresses whether the proper-only sum diverges.** |
| [teorth/erdosproblems](https://github.com/teorth/erdosproblems) data/problems.yaml | 460: status open (last update 2025-08-31), formalized yes (2026-12-12), 22 forum posts, comment "ambiguous statement". |
| P. Chojecki, [erdos-460-v2.pdf](https://www.ulam.ai/research/erdos-460-v2.pdf) (ulam.ai) | Defines rough/proper (Def. 5), proves rough values are forced, S_<n(n) ≥ f(n), mean of f ≫ log log N, so limsup = ∞ (Thm 8). Conjecture 13 would give pointwise divergence. Says nothing about the proper part being bounded or not diverging. Background only. |
| E. Li, [arXiv:2606.17955](https://arxiv.org/abs/2606.17955) (v2, 15 Aug 2026) | Average-order theorem for Erdős #1210. Cites #460 only as a related index entry (`12, ref [2]). No claim about #460. |
| FC [460.lean](https://github.com/google-deepmind/formal-conjectures/blob/3bc39c3ca064f803f3c959ece04039846e6b3b33/FormalConjectures/ErdosProblems/460.lean) at main 3bc39c3 | `erdos_460.parts.ii` tagged `research open, AMS 11, question`; no `formal_proof`. |
| FC PR [#7019](https://github.com/google-deepmind/formal-conjectures/pull/7019) (merged 12 Dec 2026, by AItoBit) | Added the three truncated questions and the Erdős–Graham variant: "The questions remain open … no limit theorem is claimed." Notes the submission omitted a "supplied research report and reduction proofs". |
| FC issue [#741](https://github.com/google-deepmind/formal-conjectures/issues/741) (open, Oct 2025) | Request to formalise 460. A commenter asks whether #7019 resolves it; AItoBit says yes. No mathematical content on (ii). |
| FC PR/issue search "460" | Only #7019 and #741 are about this problem. |
| Palomar API (`data.palomar-registry.org/api/v1/results`) | Queries "Erdős 460", "Erdos460", "erdos_460", "460 greedy coprime", "proper reciprocal sum", and `repo=svyable/erdos-460`: no entries. (Sanity check: "Erdős 514" returns our 514 entries, so search works.) |
| MathOverflow [q/506959](https://mathoverflow.net/questions/506959) "Did I solve Erdős #460?" (Jan 2026) | Fetch now returns 404. Search snippets show it was the user's own Jan 2026 post (score −7) about the **untruncated** sum diverging. Not about (ii). |
| Scribd "A Robust Solution To Erdős Problem 460" / "Beyond Erdos 460" (S. H. Benson, Jan 2026) | The user's own January documents on the untruncated version; not about (ii). Seen only as search snippets. |
| X, [@Svyable status 2011776280975286771](https://x.com/Svyable/status/2011776280975286771) | The user's own post on a density-1 lower bound for the truncated sum via Chojecki's reduction. Not about (ii). |
| arXiv / web search | No paper on #460's proper-only sum found. The arXiv API returned 0 hits for "Erdos problem 460", then rate-limited (429). |

## Gaps in the search

- The X full-archive search returned 0 posts even for queries that should match the post above, so X coverage is unreliable.
- The StackExchange API was throttled; MathOverflow was checked by web search only.
- Google Scholar was not queried directly; general web search only.

## Note on scope

The user's January 2026 MathOverflow and Scribd claims concerned the untruncated sum, which erdosproblems.com calls trivial. Any public text about (ii) should keep the scope narrow (FC's reading, part (ii), negative answer) so it isn't read as a repeat of those claims.
