# Erdős 460 novelty — lean in (2026-12-11)

Labels: PURE = Lean exit 0, standard axioms, zero sorry.
WRITTEN / COMPUTATIONAL / OPEN as marked. No resolution, no
unconditional novelty claim.

## Verdict
No mechanism earns "novel with evidence" yet. Four exact formulations
are search-negative potentially novel (ingredients standard):
CRT rough/proper mask prescription with selection fixed; shell-deficit
(SD) baseline log((1-kappa)/kappa)/log X with exact cancellation at
exponent kappa=1/2 (kappa here is prime-size exponent, not sieve
dimension) plus inactive-prime missing mass; E1/E2/E3 exceptional
trichotomy forcing; global CRT compression barrier for greedy schedule.
Documented: Chojecki rough-forced f(n), Li arXiv:2606.17955 #1210
average/almost-all + proper-only finite liminf, linear sieve/Buchstab/
Selberg constants, EES a_k bounds. Standard corollary: shift
equivalence, primorial prefix/first escape, Selberg shell tail,
owner/gap/load charging. See NoveltyPriorArt.md.

## PURE Lean novel core
research/NovelCore.lean, core-only Lean 4.36.0, -DwarningAsError=true
exit 0, zero sorry, axioms subset of [propext, Classical.choice,
Quot.sound] (11 printed). mask_realizable: fixed odd prime q, any
prescribed mask T (q not in T), infinitely many n with least omitted
prime q, anchored selection through 2q exactly 1 + window primes
[q,2q), window prime p proper iff T p, rough iff not T p.
mask_all_proper / mask_all_rough / mask_weight_independent corollaries.
Nothing claimed about offsets >2q, middle band, or divergence.
Checker research/check_novel_core.py PASS python3 and python3 -O,
88 masks, falsifier+boundary controls.

## Flip attack
research/FlipAttack.md: E2 delayed acquisition is whole gate.
PROVED WRITTEN P1 prime descent=floor divisibility, P2 E2=consecutive
cofactors M-j early-owned factors, P3 parent fibre bound with log n
loss explicit, P4 E1 parametrisation. KILLED clean root-fibre bound
(falsifiers n=221 ratio1.294>1, n=573 ratio2.147>2), standalone CRT
compression, local deficient-slab, intermediate-owner mass scarcity.
OPEN NL-E2 exceptional mass o(loglog n) on W<=C, or bounded middle
sequence. Checker research/flip_check.py PASS python3/-O.

## QA
Independent replay: Lean exit0 axioms standard; both checkers PASS
-O. Prior-art limits: Chojecki ulam v2 full text not retrieved, no
MathSciNet/zbMATH, ErGr80 p91 not original. CI exact head pending
at PR opening; do not merge until green + label recheck.

## NovelCore scope (exact, standalone copy in this directory)
`NovelCore.lean` (1103 lines, core-only 4.36.0, `-DwarningAsError=true`
exit 0, zero sorry, standard axioms only) proves, beyond EscapeFormal:
`window_iff` (exact selection through 2q; q prime / q∤n not needed for
the iff), `proper_window_iff`, abstract CRT (`crt_two` pigeonhole,
`crt_list`, `crt_list_unbounded`), `mask_realizable` (fixed odd prime
q, any mask T with q∉T, n above any bound, selection through 2q fixed
= {1}∪[q,2q) primes, proper iff T), `mask_all_proper`,
`mask_all_rough`, `mask_weight_independent` (equal `Wsum _ (2q)`).
NOT proved: anything about offsets >2q, later windows, middle band,
Selberg/linear sieve, κ-cancellation, E1/E2/E3, divergence, or
Erdős 460 itself; no priority claim (argument is Escape.md's, Lean
certification is the new part); greedy existence/uniqueness not
reproved (quantifies over `GreedyB` selections); unanchored labels
not treated. Fixed q only — CRT modulus forces n enormous vs q, so
nothing uniform in n. Correction: Escape.md's q=3 "n=8 versus 10"
is not a mask pair (offset 5 unselected and proper at n=10 since
5∣10); all-rough representative is n=16, all-proper n=8.
Verify: `ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0 lean
-DwarningAsError=true NovelCore.lean` and `python3 -O
check_novel_core.py` (88 masks, odd prime q≤23, independent scan).
