# Finite blocker graph realization

Status: unconditional finite Lean theorem and counterconstruction to graph-only obstructions, not a resolution of Erdős #460. Pinned parent PR201, 482690990d2ded5c8585ca4cd6f2e5ea7704cdf7. Imports the actual AcquisitionFixedPoint, SeedRetirement and OwnerCuts modules, with Lean 4.36.0 and no Mathlib. No mathematical priority claim.

## Exact statement

Fix a wheel W>1 containing every prime through D, D>=1; a nonempty list Q of distinct prime labels q>Z coprime to W; a list P of pairwise coprime prime targets p; and any Boolean incidence relation E on P x Q. Define

    d_p = 1 + W * product(q in Q : E(p,q))
    B = product(Q) * product(d_p : p in P).

Choose each target p>W, larger than every q and every d_r, and p>Rq for every q in Q. These explicit size hypotheses can be met for any finite prescribed graph by choosing the targets after Q (the theorem takes the lists as inputs). The empty incidence product equals 1. Repeated neighborhoods may give identical physical offsets.

The theorem realize_heavy_graph constructs arbitrarily large actual integer endpoints n with W dividing n, such that:
- the strict positive selected prefix through D is exactly {1};
- every q in Q is acquired at offset 1 in the actual anchored greedy run;
- each target p has its first hit at d_p, with 1<d_p<p and d_p^2<n, its cofactor positive and D-rough, and gcd(n-d_p,n)=1;
- on the specified inventory Q, Legal(n,Z,R,tau,(p,0),q) is equivalent to E(p,q), for the actual canonical tau;
- every row with a prescribed edge is genuinely rejected and its target acquisition occurs strictly later.

The separate prefix_cost_one lemma proves exact rational prefix weight 1. All statements retain the original strict anchored model; no replacement owner, feasible assignment or relaxed greedy history is used.

## Proof and height

Core-only CRT is proved via the finite injection of affine residues modulo a coprime modulus, then induction on pairwise coprime moduli. The construction imposes n=0 mod W, n=1 mod B, n=d_p mod p. W, B and the supplied target primes are pairwise coprime. The combined modulus is

    M = W * B * product(P).

At each q, n=1 mod q makes the always-selected offset 1 its unique owner. At each p, n mod p=d_p. Since n=1 mod d_p, the row passes the anchor test; the wheel excludes every prime <=D from its cofactor. A prescribed q divides the cofactor exactly when q divides d_p-1, equivalently when E(p,q) is true, by distinctness and primality of Q. An edge forces rejection at d_p; there is no earlier possible hit of p.

For the requested height N the proof uses H=N+D+2+sum(P)+sum(d_p^2). The generic checked CRT-height lemma gives a representative in [H,H+2M); concretely choose the least nonnegative CRT residue a and lift to a+M*(floor(H/M)+1). The combined upper bound is a written direct application of crt_height to the displayed moduli; realize_heavy_graph itself exports n>=N and the strict cutoff, not this upper bound.

## Killed route and exact wall

Arbitrary finite prime-label codegrees, high degree, and complete bipartite subgraphs are compatible with genuinely cheap *initial* ownership, even when all supplied rows are anchor-eligible and D-rough. Set E everywhere true to realize any prescribed finite complete graph with all labels acquired at 1. This is not a bound on the entire harmonic sum: the uncontrolled offsets between D and n remain. The theorem does not imply a uniform normalized demand, acquisition delays through an entire multi-slot window, or the asymptotic scale hypotheses in AllEndpointSeedRetirement.md. Its labels may share physical rows, and the complete legal label inventory can contain extra primes outside Q. Those restrictions matter.

In particular this does not falsify a weighted bound that uses the full anchored S(n)<=C or the actual relationship between log(n), target size and total supply. One must control CRT height and aggregate actual same-endpoint demand together. No unbounded bounded-full-weight sequence is constructed, nor is all-n divergence proved.

## Verification

Lean 4.36.0, warnings-as-errors exit 0. Twelve named axiom audits, all within propext, Classical.choice, Quot.sound. Independent exact CRT and gcd-prefix replay, ordinary and optimized Python: all 64 two-label/three-target graphs, five three-label graphs and four further wheel controls. These replays do not scan the full (potentially enormous) endpoint. Run bash research/heavy-graph/check.sh. No full Lake build, external submission or merge.
