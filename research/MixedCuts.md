# Charging both sides of the same prime incidence graph

## Lean theorem

[Parent draft #187 at 440159f](https://github.com/Svyable/erdos-460/tree/440159fd3f3d19fafb132b6ffddc9be71e686519/research) fixes the same-endpoint ledger and prime multiplicity budget. Erdos460.Mixed.actual_joint_core in MixedCuts.lean extracts **one family** in which every surviving target and every legal blocker is used many times. They also satisfy a strict inequality for every mixed subset, counting shared rows once.

At a fixed \(n>0\), let \(L\) be a duplicate-free list of distinct rows \((p,j)\). Require a prime \(p\le n\), \(j<J,\ j<\lfloor n/p\rfloor\), \(J\le Z,\ 1\le R\le Z\). Give each row a nonnegative integer weight \(w_r\) satisfying \(p w_r\le D \ell(p)\), with \(\ell(u)=\lfloor\log_2 u\rfloor\). Use the actual acquisition ledger \(\tau\). Every row must have a legal label. The graph retains **all** legal labels. A label \(q\ne p\) is prime, divides \(\lfloor n/p\rfloor-j\), and satisfies
\[
 Z<q,\qquad 0<\tau(q)<n\bmod p+jp,\qquad Rq<p .
\]
The offset-zero owner is excluded. These conditions are exactly the parent predicate. No estimate for the number of qualifying rows enters the proof.

For integers \(K,H\ge0\) let \(A=8DK,\ B=2RDH,\ c(u)=\lfloor n/u\rfloor\ell(u)\). Write \(W\) for total **row** weight in this note. There is a sublist \(S\) such that
\[
 R\,W(L)\le R\,W(S)+(A+B)\ell(n).
\]
In particular, any supply greater than this allowance after scaling forces a nonempty \(S\). The empty sublist is permitted when supply is small.

1. Every live label touches more than \(K\) **distinct targets** in \(S\). Every live target has more than \(H\) slots in \(S\). For any choice of legal blockers on these slots, distinct_blockers proves that their labels are distinct. Their owners may coincide.
2. Given **any** set \(Q\) of live labels and \(P\) of live targets, not both empty, let \(U\subseteq S\) be the rows with label in \(Q\) **or** target in \(P\). Then
\[
 A\sum_{q\in Q}c(q)+B\sum_{p\in P}c(p) < nR\, W(U).
\]
Here the same prime can occupy two different roles. A row seen in both directions contributes just once on the right.
3. Every retained row keeps its full original neighborhood. Every incident label still satisfies \(q\mid (n\bmod p+jp)-\tau(q)\) in the actual history.

## Proof

Subtract the two costs of the live prime sets from \(nR W\). Whenever a proper sublist has at least the same surplus, pass to it. The length decreases, so a final sublist exists. The proof uses only natural numbers by cross-adding costs. The bound \(\sum_{p\le n} c(p)\le n\ell(n)\) follows from the product of distinct prime divisors of each integer up to \(n\), already proved in PrimeTicket. Applying it once per role bounds the loss.

Deleting \(U\) saves at least all the displayed fees. Strict decrease of surplus gives the inequality. For each individual label the parent ticket estimate caps one row at \(8D c(q)\) in units of \(nR\). For each individual target the floor bound \(n\le2p\lfloor n/p\rfloor\) caps a row at \(2RD c(p)\). Thus the two degree conclusions hold simultaneously. A prime \(q>J\) cannot divide two distinct slot cofactors with the same target, since it would divide their nonzero difference of magnitude less than \(J\).

## Falsifier to separate testing

At \(n=73,\ R=Z=J=1\), the complete two-row restriction is as follows. Both labels are acquired at offset 1. The graph is the same genuine fixture used by the [earlier prime-core work](https://github.com/Svyable/erdos-460/blob/1a784e536698a8bd9f4fef9a63b1a48abc32d5a5/research/PrimeCore.md). Here it tests a different assertion.

| Row | Offset | Cofactor | Legal labels | Weight with D=319 | Scaled mass |
|---|---:|---:|---|---:|---:|
| (11,0) | 7 | 6 | 2, 3 | 87 | 6,351 |
| (29,0) | 15 | 2 | 2 | 44 | 3,212 |

Use the **free rates** \(A=1,\ B=352\) in mixed_cut. They illustrate the strict cut principle separately from the special \(K,H\) degree tariffs. All one-sided cuts pass. The full cut costs \(9,212\) against \(9,563\) available. Yet label 3 and target 11 both charge the first row. Their combined fee \(24+352\cdot18=6,360\) exceeds 6,351 by nine. Lowering \(B\) to 351 restores every cut in the independent replay. The declarations graph_73, one_sided_73 and mixed_failure_73 certify the graph, arithmetic and failure of strict surplus stability at 352. There is no counterexample here to either alternative of #460.

## Written normalization and exact remaining implication

Let \(X=\log n,\ J=\lfloor(\log X)^2\rfloor,\ R=\lfloor X^{1/4}\rfloor,\ Z=X^\alpha\) with fixed \(\alpha\ge1\), using its floor in the integer graph. For [the #170 row weights](https://github.com/Svyable/erdos-460/blob/d327350599674839c2bc544013d803aba396c6e7/research/AllEndpointSeedRetirement.md), choose \(D\) divisible by all target primes, \(w_r=D\ell(p)/p\). Since \(\log P\le 2\log(2)\ell(p)\) when \(P<p\le2P\), the lost normalized mass is at most
\[
 (16K/R+4H)\,X\log Z/J.
\]
Taking \(K=\lfloor X^{1/8}\rfloor,\ H=\lfloor\sqrt{\log X}\rfloor\) makes this \(o(X)\). Thus, **conditional on** a supported supply of order \(X\) at those endpoints, a family of order \(X\) remains with both degree thresholds growing. The analytic normalization and supply are outside Lean. The thresholds give a precise test for a proposed contradiction. On bounded full anchored cost endpoints, exclude every such heavy family by exhibiting a mixed subset with insufficient union weight, or prove an equivalent upper bound for all these families. This last arithmetic implication is open here. The other demands of the full pointwise problem remain separate.

## Replay

Run `bash research/check-prime-multiplicity.sh` with Lean 4.36.0. A standalone binary can be selected with PRIME_MULTIPLICITY_LEAN. The gate rebuilds the seven-module closure with warnings as errors and checks 33 named declarations in the last three modules. It also checks all printed imported axioms. This child fixes an unused simplifier argument and a reserved identifier in the two parent modules. The independent replay computes anchored gcd histories, caps its exhaustive row searches at seven rows while keeping all their incident labels, checks every subfamily and mixed subset in those tests, and exercises the empty and perturbed controls. No registration or priority claim.
