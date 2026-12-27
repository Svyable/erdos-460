# Persistence with a bounded root weight

The theorem persists_iff_packet is an equivalence for the sifted LocalLink
model. It imposes no cardinality bound and no pairwise coprimality assumption.
The roots are members of the forest. The endpoint is free and is not a root.

Fix B ≥ 0 and D. Suppose that at arbitrarily large endpoints there are
forests with root weight at most B and nonroot weight at least ε > 0.
Only nonroots admitting a direct link to a root or the endpoint must pass
the preliminary sieve d < 2q^D for every prime divisor q.

Then there are fixed K, k ≥ 1 and η > 0 such that for every prefix A,
one can find a single generation of sifted children of weight at least η
at some n ≥ A. Every child m uses a root t at age b = n − t > A,
and a prime p shared with that root. For some J < K it satisfies

    t = m + kp,    floor((n-m)/p) ≤ 2^J,
    2bH(J+1) ≤ p floor(log₂ p) < 2bH(K+1).

Here n ≤ 2^H. The root weight still costs at most B. The converse takes
the union of these children and roots. No auxiliary generations are needed.

## Why the upper cut is strict

The existing cofactor estimate costs (C + δ(J+1))/p for each label.
Choose K with C ≤ δK. When a label reaches the upper cut, increase J to
max(J,K). The quotient still fits and the bit inequality still holds.
The charge is now at most δ floor(log₂ p)/(bH). Summing over all labels
uses at most H bits. This saves the full factor 1/b even with many roots.

For b ≤ A and for the endpoint, apply sifted_row at accuracy δ/(A+1).
This changes the required sieve cutoff but leaves K unchanged. Charge
later generations against half the nonroot weight. With E the strip of
critical children the result is

    W(nonroots) ≤ 2 W(E) + 2δ(1 + W(roots)).

Take δ = ε/(4(1+B)). Each child in E chooses one link. Its multiplier
lies in [1,2^K], so some multiplier carries at least ε/(4·2^K).
If each multiplier failed at a prefix, the maximum of those prefixes
would exclude them all. Hence one fixed multiplier works arbitrarily late.

This does not decide whether these packets exist. It does not prove
RoughDiverges or FullDiverges. The equivalence concerns arbitrary roots
under a weight budget. In particular, its reverse implication makes
no claim that the constructed roots are actual greedy marks.
