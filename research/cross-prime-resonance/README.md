# Erdős #460: cross-prime resonance and a causal Jacobsthal escape lemma

Base: 2c95241c26b24a660590ff430079665f0f412ce0.
Branch: research/cross-prime-resonance-20261212.
Core Lean 4.36.0, warnings as errors, no Mathlib and no custom axioms.

This is a novel Lean mechanism relative to our existing formalization,
not a claim of mathematical novelty/priority or a resolution of #460.

## Mechanism 1: first-hit descent in the actual greedy scan

Let Atomic p, 0<r<p, r<n, n%p=r. The candidate r is the
first possible positive offset carrying p, so it cannot have an
earlier p-owner. If the candidate is rejected, the chronological
prime-owner theorem produces a real earlier selected c<r and
atomic q<=r<p dividing both n-r and n-c.

If gcd(r,n)=1, then the zero anchor cannot be the owner:
0<c<r and the blocker q<r<p strictly descends in prime size.
The strict statement is FALSE for anchor-divisible residues:
n=8, p=3, r=2 is a fully Lean-certified counterexample.

## Mechanism 2: crossing two coprime prime lattices

For i<j and r+j*p<n, if q is coprime to p and divides
both n-(r+i*p) and n-(r+j*p), then q divides j-i.
The new BlockedIndices executable filter and its Lean theorem
show at most ONE q-hit among L<=q consecutive p-hit indices.
A length-five counterexample with q=3 verifies that the
window-size hypothesis cannot be discarded.

## Mechanism 3: Jacobsthal-type finite cover deficit

If every index i in 0..L-1 is covered by some q in a given
finite list qs, each q>=L and coprime to p, then

    L <= qs.length.

The proof selects an actual covering q per index and certifies
injectivity via the cross-prime spacing theorem. It requires
neither independent residues nor a pairwise-distinct blocker list.

The contrapositive guarantees an unblocked p-hit whenever
qs.length<L. The causal bridge defines BlockerComplete, which
requires that every REJECTED p-hit is actually blocked by some
q in qs. Given BlockerComplete and the finite count, the
actual greedy scan must SELECT a p-hit. If p divides n-r,
it really acquires p. Every quantifier refers to the SAME n.

The positive example n=13, r=3, p=5, L=2, qs=[2]
has the initial p-hit 3 rejected and the next p-hit 8
accepted. All hypotheses and this acquisition are Lean checked.

## Exact wall

There is NO unconditional bound here on the cardinality of a
COMPLETE blocker list for p-hit progressions along a hypothetical
bounded reciprocal-weight sequence. Other factors can be newly
acquired by later owners while earlier p-hits are being rejected.
Thus a smaller set of initially owned factors is not necessarily
BlockerComplete for the full scan. Any complete solution must
bridge this dynamic growth and charge its cost without fake
independence, at one endpoint n.

No conclusion that T(sqrt(n)) diverges, or that a bounded
full-weight subsequence exists, is proved.

## Verification

Run from repository root:

    bash research/cross-prime-resonance/check.sh
    python3 research/cross-prime-resonance/replay.py

The clean Lean build recompiles the existing proof stack in a
temporary OLean directory with -DwarningAsError=true and audits
#print axioms. Only propext, Classical.choice and Quot.sound occur.
No sorry/admit/custom axiom. Independent exact Python replay
covers first-hit descents and anchor exceptions, 52k crossing
windows, and the n=13 causal acquisition; -O is rejected.
