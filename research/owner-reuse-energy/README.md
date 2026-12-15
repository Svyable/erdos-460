# Erdős #460: quadratic owner-reuse obstruction

2026-12-12. **Finite Lean theorem (local clean replay exit 0); analytic implication still OPEN.** Agent-assisted; novelty not established. No solution of full #460, no Palomar/upstream submission. Exact anchor convention: HalfRough.Greedy true n B, strictly 0<a<n. No shift or convention change.

## Pin and exact claim

Base PR #122 at 5b675c136e17baf956dd2b83e941c60b3bca85b7. Parent blobs HalfRough.lean 9d932b69f74dd8c2ca8b194862a024b41bece8cf, QuarterRough.lean 49199764631992f8777d23af2fcfffcde873fb43, OwnerWheel.lean 56ca454a13d3176797d9e77d3858c7ffeffe8e28. Related #130 global prime capacity, #135 dyadic far tariff, #137 locked-wheel counterexample (uniform local charge false), #95 StrictCore (analytic upper error still written). No claim that those branches have merged or that their status transfers. Literature/registry-wide novelty audit not completed; weighted Cauchy–Schwarz is classical.

Let n be even, Y an upper bound on primes dividing n, B its actual anchored greedy selection. Let R be any finite set of rejected quarter-rough offsets satisfying 8<=a<n and 3Y<a (quarter-rough means all prime factors of n-a exceed a/4). Let O be all actual selected positive offsets. For each b in O, let P_b consist of all prime witnesses with a=b+2p in R, OwnerTarget n b p, and 2b<a. This is the all-witness ledger, not an independently chosen feasible assignment; duplicates across owners are permitted, never duplicates of p within one owner.

Define S=sum_{b in O}1/b, W=sum_{b in O,p in P_b}1/(b+2p), and
    E=sum_{b in O} sum_{p in P_b} sum_{q in P_b, q!=p}
          b/((b+2p)(b+2q)).
E counts ordered distinct-prime pairs. No prime-pair independence assumption.

The kernel-checked result is
    sum_{a in R}1/a <= W,     W^2 <= S (W/2 + E).
The Lean energy uses the exactly equal expression
    sum_b (1/b)[(sum_p x_bp)^2-sum_p x_bp^2], x_bp=b/(b+2p).
The first inequality is #122's actual selected-owner transfer plus a nonnegative image-sum bound. The second is independent of the number of witnesses per owner.

Proof: x_bp<1/2; Cauchy–Schwarz in weighted form gives
    W^2 <= S sum_b (1/b)(sum_p x_bp)^2.
Since x_bp^2 <= x_bp/2, subtracting the diagonal proves the desired bound. Expanding a square with the diagonal removed yields the ordered-pair formula. The theorem also handles empty ledgers, multiple owners of a target, and a single-owner multiple-prime bill. For the empty ledger both sides vanish. These are finite statements over exact rationals, no analytic estimate used.

## EXACT MISSING IMPLICATION (sufficient route, not equivalence)

For an endpoint n with a fixed eligible quarter-rough window, let Q be the reciprocal mass of ALL candidates in that window and R its actual rejected subset. Then W>=Q-S, and for S>0,
    E >= W^2/S-W/2.
If S<=C with C>0 and Q>=2C, monotonicity of w^2/C-w/2 on w>=C implies
    E >= (Q-C)^2/C-(Q-C)/2.
Thus on any hypothetical bounded-weight subsequence on which Q->infinity, its **same-endpoint** all-witness pair energy must have liminf E/Q^2 >= 1/C.

A sufficient analytic bridge for the exact primorial route is: on every cofinal exact-primorial sequence on which the deep upper term of #95 remains bounded, produce one eligible lower window on those same endpoints with Q->infinity and E=o(Q^2). This would rule out bounded full weight on exact primorials. It is NOT a proved estimate, NOT a necessary characterization of divergence, and NOT a proof for every integer n. Neither candidate supply nor the subquadratic incidence estimate is currently discharged. If Q does not diverge, this route cannot fire. The actual full pointwise conjecture still needs nonprimorial endpoints; alternatively an explicit unbounded bounded-full-weight sequence would settle it negatively.

A more arithmetically aggressive sufficient bound replaces E by the sum over *all* positive b in the window's predecessor range and distinct witness prime divisors of n-b (drop selected-owner restriction, preserve the actual wheel/offset tests). This majorizes E by positivity but may be too expensive; test before attempting to prove it. #137 specifically warns against dropping endpoint height. Under #135's far tariff (separate source), one can instead restrict to near-only rejected targets, paying far mass first, replacing Q-S by Q-2S. That variant is WRITTEN and conditional on the separately certified tariff, not claimed Lean-checked here.

## Verification and replay

Lean 4.33.1 (commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6); Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Fresh isolated directory, exact pinned parent blobs, compiled HalfRough, QuarterRough, OwnerWheel, ReuseEnergy in that order with -DwarningAsError=true and -o. All four exit 0. All eight new named #print axioms declarations report exactly propext, Classical.choice, Quot.sound; no sorry/admit/custom axioms in the new source. Verified tested Lean blob e43cbe5e357a4216dd3d6ca27e8331f35e8e4e74. Local scoped build, not full repository Lake build; remote exact-head CI is a separate gate.

Independent finite Python code uses direct prefix gcd scan, primality by trial division, exact Fraction, and canonical witness choice (one witness per rejected offset). Canonical ledger is a subledger of the all-witness ledger. Both normal and optimized runs: 407 endpoints (400 complete anchored scans plus seven exact primorial prefixes through 23), 13,675 quarter candidates, 188 omitted rows, 11 positive-energy endpoints. The exact P(19)=9699690 prefix has selected b=31 and omitted a=89,149 with p=29,59; their ordered pair energy is 62/13261. Boundary x=1/2 equality (generic lemma only), empty control, actual collision/reuse control. These finite tests do not establish asymptotic behavior. Same-agent mathematical and computational lanes, not external referee verification.

Repro: python3 research/owner-reuse-energy/replay.py and python3 -O research/owner-reuse-energy/replay.py; workflow compiles the four sources with pinned Mathlib and checks exactly eight axiom reports. See source and workflow. No resolution or promotion.
