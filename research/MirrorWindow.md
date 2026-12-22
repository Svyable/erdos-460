# A common rough tail on a symmetric window

Write L(t) = floor(log₈ t). A window of radius r at c uses one fixed finite
set S of translated integers. For every n from c−r through c+r, each m in S
belongs to the rough set at n, its offset exceeds L(n), and the sum of
1/(n−m) over S exceeds C. In particular both reflections c−j and c+j
work for every 0 ≤ j ≤ r. Only the denominators change.

## Starting at the right and working through the middle

Take t with rough tail above C+1 after L(t). Write L = L(t).
Discarding offsets L < a ≤ 2L costs at most one, since there are at most
L of them. Fix the remaining marks. At every t−L ≤ n ≤ t their offsets
are still greater than L ≥ L(n). The roughness condition gets weaker as
n decreases, and every reciprocal gets larger.

Choose 0 < D and 2r+D ≤ L. The last possible center at or before t−r
in a prescribed class modulo D lies less than D steps back. Thus both
ends of its window fit. The same t works for every budget and residue.

For a given large X, start the finite-height sieve at X+L(X). The
[local theorem](MirrorWindow.lean) puts these windows inside
[X, X+L(X)+reach(M,X+L(X))) with M depending only on C, for every
2r+D ≤ L(X). See [the height bound](HeightTail.md).

## What the residue topology sees

Embed n as the sequence (n mod (k+1)) for k ≥ 0. Take the closure in the
product of discrete naturals, so neighborhoods inspect finitely many
moduli. Given any sequence f(j), match f(j) modulo (j+1)! with a new
center g(j) supporting a window of radius j and mass greater than j.
Every fixed coordinate eventually agrees. This even matches the residues
of the reflected points for any fixed shift when subtraction is defined.

Consequently centers of arbitrarily late, arbitrarily wide, high windows
have the full residue closure. A hypothetical bounded subsequence and its
high-window shadow would be indistinguishable by any fixed finite list of
congruences. The shadow may occur at a much greater height. Neither a
bounded subsequence nor pointwise divergence follows.

The finite control rejects retaining the untrimmed set. At t = 9 the
mark 7 has offset 2, but at 8 its offset is exactly the excluded cutoff 1.
