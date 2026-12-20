# Erdős 460(iii): a backward proof map and a two-sided wheel test

**Written reduction and exact controls. No new Lean theorem, no novelty claim, and no resolution of (iii).**

## Start with the conclusion

Call an offset (a) rough at endpoint (n) if (1 ≤ a < n) and no prime (p ≤ a) divides (n-a). Testing all integers (2 ≤ q ≤ a) is equivalent. Let (R(n)) be the sum of (1/a) over these offsets. The rough-membership bridge in [PR #301](https://github.com/Svyable/erdos-460/pull/301) identifies this with the exact FC rough sum. The target is:

> For every (T), there is (N) such that every (n ≥ N) has (R(n)>T).

- **Backwards:** a disproof needs one fixed (T) and arbitrarily late endpoints with (R(n)≤T). Empty short prefixes alone do not supply that certificate.
- **From the end:** the tail above (n^ε) costs only an (ε)-dependent constant ([PR #276](https://github.com/Svyable/erdos-460/pull/276); exact band interfaces in [#300](https://github.com/Svyable/erdos-460/pull/300)). For a proof, it is enough to force unbounded mass below that cutoff. If using positive powers as lower cutoffs, the lower exponent must be allowed to depend on the target (T): the sum between two fixed positive powers is uniformly bounded by the shell upper estimate.
- **From the middle:** eventual exact actual-endpoint packets are equivalent to the target ([#298](https://github.com/Svyable/erdos-460/pull/298)); the new work must force the packets to exist, not redesign their verifier. The density-one theorem does not rule out even one arbitrarily late bad cluster.
- **Across endpoints:** [#286](https://github.com/Svyable/erdos-460/pull/286) tracks aging and expiry. To use a neighbor as a donor, separately prove that every sufficiently late endpoint has a donor with enough mass on the retained bands *and* pay the transport loss on those bands. No requirement that every band be good.

## Exact forward shadow and left reflection

Fix (D≥2) and (P>D) divisible by every prime up to (D). Define (R_D(n)) by restricting to offsets at most (D). For (0≤h<D),

$
R_D(P+h)=R(h)+\frac{1}{h+1}+\mathbf 1_{h=1},
$

where (R(0)=R(1)=0). In fact the offsets below (h) are exactly the rough offsets of (h). For (a<h), compare (P+h-a) with (h-a) modulo each prime up to (a). At (a=h>0), the translate is (P), so the offset survives only for (h=1). The offset (h+1) always survives since its translate is (P-1). For (a≥h+2), a prime divisor of (a-h) is at most (a) and divides (P+h-a), so nothing survives. This proves the formula, including the two boundary cases.

On the opposite side, if (h≥1) and (a+h≤D), the relevant divisibility is that of (a+h): each prime up to (a) divides (P-h-a) iff it divides (a+h). For (a≥h), composite (a+h) has a prime factor at most (a) (otherwise `a+h ≥ (a+1)² > a+h`). Thus that left-side slice is exactly the prime indicator of (a+h). The two directions do not have the same survivor shape.

## A local-average trap with a quantified seam

If (2≤A≤B≤D), then **every** endpoint in the block `P, …, P+A−2` has zero rough mass on **all** offsets in ([A,B]). Consequently the average of that band anywhere across this whole block is also zero. With (P=D!) these blocks occur arbitrarily late; one can also take any suitable multiple of a fixed wheel. This falsifies an argument that averaging nearby endpoints always repairs a below-wheel band. It does **not** rule out donors on higher, adaptive cutoffs and does not produce a bounded subsequence of the full rough sum. For the forward seam include (h=A-1) as a positive control: offset (A) now survives, so the plateau length cannot be increased for that band.

Checked with exact integers: 94,170 forward membership comparisons over (3≤D≤45), (P=kD!) with (1≤k≤3), (0≤h<D), (1≤a≤D), including 45,537 strictly above-seam blocked offsets, plus 23,526 left-side prime-indicator comparisons on the stated slice. A mutant dropping the (h=1,a=1) case fails at (D=3,P=6,n=7); dropping the divisibility hypothesis fails, for example, for the predicted seam (P=9,h=1,a=2).

**Next live wall:** find uniform actual-endpoint mass on enough above-wheel bands (or rule out bad blocks at a transportable scale using estimates for those bands, not below-wheel averaging). A finite-prefix obstruction has to be charged against the remaining tail before it can be called a disproof.
