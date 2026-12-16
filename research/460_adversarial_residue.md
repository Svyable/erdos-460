# Erdős 460(iii) attack 4 — adversarial residue (2026-12-16, computational)

Definitions per `FC460Reference.lean`: selected `a<n` greedy, offsets `d=n-a`
pairwise coprime; rough iff no prime `p≤a` divides `d`; weight `1/a`.
Band `k` = `a∈[2^k,2^{k+1})`. Selection of `a<A` depends only on `a'<a`,
so `a<65536` band sums are exact at any `n>65536`.
Script: `research/check_460_adversarial_residue.py`; raw data:
`research/460_adversarial_results.json`, `research/460_adversarial_addendum.json`.
Labels: computational only. A stall is a bounded-subsequence LEAD, not a
disproof; growth on tested families rules out those constructions, not
worst case. No Lean claim in this packet.

## Controls (all pass)
- Sieve greedy == naive gcd oracle, full range, n∈{50,97,200,499,500}.
- Primorial exact: `n=kP` (P=y#, y∈{2,3,5,7,11,13,17,19}, k∈{1,2,3,5})
  rough through `a≤y` is exactly `1`; `n=kP+1` through `a≤y+1` exactly `3/2`.
- Boundary: `a=1` rough term `1` always.
- Stated kill verified: `n≡12 (mod 30030)` proper-covers every `a∈[14,28)`
  via primes ≤13 (band k=4 residual 0.032 comes from a∈[28,32)).

## FALSIFIER — cover-optimal residue does not suppress rough
Optimising residues `c_p=n mod p` to minimise uncovered weight
`Σ_{14≤a<65536, ∀p≤13: a≠c_p mod p} 1/a` (an upper bound on rough there)
gives 1.476 at c=(0,0,4,2,3,4) vs primorial c=0 bound 1.703. But exact
greedy rough (a<65536) at that residue (n=2214 mod 30030, n≈9.01e6) is
2.174–2.226, WORSE than primorial 19# 1.779 and no better than random
(mean 2.137, range 1.968–2.384, 6 samples). Same at p≤19 (2.259–2.265)
and p≤23 (2.448–2.471; cover objective ignores a<14, weight moves
earlier: bands k=1..3 contribute 0.875). Covering by small primes is the
wrong objective: primorial wins by converting early weight to PROPER
(proper 1.606 at 19# vs 0.185 at 19#+1, 1.10–1.15 adversarial), not by
covering more.

## EXACT WALL — prime-offset floor in every successive band
For bands k≥9 rough weight is residue-independent and entirely prime-d
(composite-d rough = 0 for k≥9 at n≈1e6 full profile): ≈0.048–0.051/band
at n≈1e6, ≈0.041–0.044 at n≈1e7, ≈0.033–0.037 at n≈2e8–6e9, tracking
`ln2/ln n` (prime density × band harmonic weight). A residue class mod
small primes cannot kill `d=n-a` prime with `d>a`: those terms are
automatically rough and empirically almost always selected. Suppression
is confined to small bands k≤8. With ~log2(n) bands each ~ln2/ln n, the
prime-d contribution totals O(1) — consistent with a bounded rough sum
along primorials, and the obstruction to proving divergence band-by-band.

## Primorial stall (lead, not disproof)
Rough a<65536: 19# 1.779, 2·19# 1.821, 23# 1.737, 29# 1.761; proper
≈1.61–1.72 throughout. Full profile n=990990=33·13#: rough 2.043,
proper 1.555; n+1: rough 2.530, proper 0.260 (distinguishes (iii) stall
from (i): primorial total stays high via proper). Adversarial full
n=993204: rough 2.330, proper 1.174. Random full: rough 2.791.

## Next flip
Prove or falsify the prime-d band floor uniformly: selected prime offsets
in band k contribute ≥ c/ln n (selection rarely blocks prime d), giving
rough ≳ const along every sequence but no divergence; or find n where
selection blocks most prime d in many bands (needs earlier selected
multiples of those primes — the only mechanism that can beat the floor).
Lean core candidate: primorial controls above (finite, exact) formalised
against FC460Reference definitions.
