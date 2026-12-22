# Erdős #460: first-visit loss versus exact second-visit recovery

This extends the factor-depth and residue-descent branch. The actual literal
scan is inherited from Depth460.lean, including forced 1 and optional 0.
The formal adapter to the exact upstream Mathlib Finset recursion remains
separate. Parts (i) and (iii) remain open.

## Retry theorem

Suppose p is prime, 0 ≤ r < p, r is absent at its deadline and r+p<n.
If the retry at r+p is rejected, then a prime q≤r+p satisfies

    q ∤ n-r,       p ≡ n-r (mod q).

Proof: let b<r+p be an earlier selected blocker. A prime factor q of the
gcd divides n-(r+p) and r+p-b. If q also divides n-r, subtraction gives
q|p, hence q=p. The inequalities force b=r, contrary to the absent first
visit. Otherwise q is exactly one of the missing-prime residue defects.
The congruence follows by adding p to n-(r+p).
Note that the lemma does not actually require p|n-r: that usual first-visit
hypothesis is stronger than necessary.

Thus first-visit root congestion is not the quantity we should charge.
Charge the union of actual defect residue classes, while keeping all accepted
recoveries. Overlaps are allowed. No uniform bound on the defect union
is claimed.

## Clean centered family and the anchor trap

For 4≤B<n suppose every prime ≤B divides n-2. Then in the anchored scan
the selected positive offsets through B are exactly

    {1,3} ∪ {p+2 : p>2 prime, p+2≤B}.

The selected rough offsets are exactly {1,3}, since every p+2 is proper.
For each p>2 with p+2≤B, the first visit is n%p=2 and drops to the
zero anchor via q=2, yet the second visit p+2 is selected.
For example n=212,B=7 gives anchored [0,1,3,5,7] and unanchored [1,2,3].

The proof is one cut: an even shift beyond 2 is blocked by 0; an odd
composite shift d=a-2 is blocked by an earlier q+2, for q a proper prime
divisor of d; all odd prime shifts are forced by the no-defect lemma.
Offset 3 has no possible blocking prime.

Written consequence: choose n=2+primorial(B), and increase B. The prefix
total mass diverges by the classical divergence of the reciprocal prime
series (shifted by 2); its rough mass is exactly 4/3. This says nothing
about the whole rough sum beyond B, and does not establish pointwise
divergence for arbitrary n. A lower bound on recoveries outside the
perfect CRT shadow remains the exact wall.

## Replay

Lean 4.36.0 core only. `bash verify_retry.sh` compiles both modules with
warnings fatal, independently replays Retry460, audits the 15 named
standard-only declarations, rejects a deliberate invalid strengthening,
and runs the deterministic finite controls. The source is a fresh
derivation; no third-party proof copied.
