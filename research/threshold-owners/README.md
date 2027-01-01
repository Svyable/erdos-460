# One endpoint, one band per blocker

Erdős 460(i) and (iii). Finite reduction for the strict anchored process on main b8239c46c9c78dba60356739499300e62af9ea51. The initial zero is selected and never contributes reciprocal mass. The analytic supply needed for divergence is open.

[Fixed-wheel counterexample and GLₙ scale check](Obstruction.md) · The later proof stress-tests the six-slot diagnostic.

## Arbitrary mixtures with the actual owner clock

[Mixed.lean](Mixed.lean) removes the ordering restriction on the queries and needs only a frozen **selected** prefix at each left cut. Choose greedy selection or self-roughness independently at each target. For every lost target d there is a prime p dividing n−d whose actual acquisition time τ(p) lies in the same band. In particular the number of compromised bands is bounded by the number of distinct actual acquisition times of the tested primes. The theorem supplies Charges directly to joint_loss, clean_band, no_simultaneous_drought and mass_bound.

1. If d was rejected, choose a genuine earlier selected blocker, even for a rough query. Its owner lies after the left cut because d passed the frozen test.
2. If d was selected, a loss must be a roughness failure. Take a small prime divisor p of n−d. Its owner is **d itself**. Its first residue n mod p is earlier, positive, and cannot be forced, since a forced offset is selected. Every later frozen target must be coprime to n−d.

The distinction between an earlier blocker and a current payment is essential. In the second case charging the owner time does not assert that a mark blocks itself. Risk allows exactly these two types of possible charges as an upper bound. The prime witness may depend on selection. At 43, use prime 7 owned at 1 to explain the early loss at 8 and prime 5 owned at 18 for the loss at 38. A preassigned label 5 for both would fail. The independent mixed test enumerates all assignments of the two predicates on small frozen bands.

## An alternative certificate with a single switch

Fix a single endpoint n and nondecreasing natural cuts u. Take any finite set I of band indices, allowing gaps and repeated cuts. Targets Tᵢ are subsets of (uᵢ,uᵢ₊₁] strictly below n. At a chosen switch c, count actual greedy selections through c, then demand self-roughness. A self-rough offset d has no prime divisor of n−d at most d. By ForcedDescent.forced_iff_all_earlier it passes every earlier comparison, so it is also greedily selected. The switch can be inside a band.

Each target must pass the comparisons frozen at its left cut. Early targets test every selected offset through the cut. Late targets test every offset through it. All tests use the same n. Offset zero is always tested. These hypotheses can fail, so arbitrary presieved targets cannot be substituted.

Take P containing the primes p ≤ d dividing n−d on the chosen targets. Use the ledger owner time τ(p), with n as sentinel. Define

$$
t(p)=\begin{cases}
\tau(p)&\tau(p)\le c,\\
n\bmod p&\tau(p)>c.
\end{cases}
$$

An early rejection has an actual owner in the same band. A late roughness failure has a first residue r strictly between the cut and d. If the owner was acquired by c, then r ≤ τ(p) ≤ c < d, so the same clock still works. This proves the joint charging property. The number of bands suffering even one loss is at most the number of distinct clock values on P. Empty bands count as clean, so use nonempty targets when asking for positive supply.

## A stronger price than counting every incidence

For label p, allow a loss of d only when p divides both n−d and n−a at some earlier a in the same band. For early d the proposed owner a must itself pass the frozen prefix. **Discard a if it shares any factor with any later target.** Such a later target has already passed all selected offsets through its own left cut. It need not be selected. This removes a via a factor different from p.

Use nonnegative integer weights wᵢ(d). Let Cᵢₚ be the sum of weights of allowed losses in that band for p, counting each d once per p. The maximum over an empty set is zero. For target weight Wᵢ and actually retained weight Aᵢ,

$$
\sum_{i\in I}(W_i-A_i)\le\sum_{p\in P}\max_{i\in I} C_{ip}.
$$

Thus if total target weight exceeds the right side plus the sum of local caps bᵢ, at least one band beats its cap. This compares many bands at one endpoint. Using different endpoints for the maxima would lose the common clock.

If wᵢ(d)d ≤ D with D positive and total target weight covers the joint bill plus KD, the actual reciprocal mass is at least K. At c=0 this gives a sufficient finite condition for (iii) with no knowledge of greedy decisions. At c≥n it bounds (i). For (iii) one must still construct such certificates for every K and every sufficiently large n. The full prefix test can be costly. In particular a late failure requires r < d/2 and r > uᵢ, so narrow late windows may simply encode roughness in the input. No uniform analytic gain is claimed.

## Regressions

* At n=43, prime 5 has first residue 3 and defeats roughness at 8. Its actual owner 18 blocks 38. Both targets pass their respective old prefixes for cuts 0,8,38 in the reverse order of conventions. This rules out insisting on that same predetermined label in both bands. It does not rule out choosing better witnesses as above.
* At n=73, target 8 and potential owner 3 share factor 5. Later target 24 passes the selected prefix through 8. Its translate 49 shares 7 with 70 at 3, excluding 3. Target 8 is selected but fails self-roughness.
* The independent Python scan exhausts n from 2 through 150 for three switches and five widths with integer weights floor(10000/d). It compares the joint bill to the sum of unpruned local prices. The tests include equal bills and strict improvements. This is a finite comparison, not asymptotic evidence.

## Reproduce

See [the workflow](../../.github/workflows/threshold-owners.yml). It stages the existing AcquisitionFixedPoint and ForcedDescent sources unchanged, uses Lean 4.36.0 and Mathlib fc4f59e5, compiles warning-fatal, replays each module with leanchecker, audits public names and runs the GCD scan. This is a research certificate, outside the Comparator challenge modules.

[Monotone.exists_gap](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ForMathlib/Combinatorics/CardBound.lean) motivated the ordered-cut argument. The proof here is independent. Compare [first-hit triangularity](../first-hit/FirstHitTriangle.lean) and [weighted Hall](../weighted-hall/ActualOwnerHall.lean). The extra ingredient is one clock for two acceptance predicates, with cross-factor rejection of possible owners from later open targets.

## An independent price bound for the rough-only case

Ablation on the 745 rough-only systems found no improvement from the later-target exclusion. This is structural. A later target tested against the whole prefix already avoids every earlier translate. For (iii) we therefore use a different relaxation that needs no full prefix.

[Wheel.lean](Wheel.lean) takes a finite union T of arbitrary offset bands at the same n. Require all n−d to be coprime to 6 and free of prime factors p with 7p ≤ d. Any nonrough target must have a prime label with p ≤ d < 7p. For any fixed p let R be the set of its such hits. Its cofactors (n−d)/p are 1 or 5 mod 6. Two identical residues would force a gap of at least 6p. Thus there are at most two hits, separated by at least 2p. They cost at most

$$
\sum_{d\in R}\frac1d\le \frac1p+\frac1{3p}=\frac4{3p}.
$$

The Lean statement permits arbitrary nonnegative integer weights with d w(d) ≤ D. The theorem rough_wheel sums the resulting floors over a covering set of labels. The price is paid once across the union. At n=40, p=5, offsets 5 and 15 attain equality. Including the endpoint 35 would add a third hit and violate the price. The pointwise row bound is sharp. Simultaneous sharpness over many labels does not follow. An independent rational scan through n=500 also checks composite row labels.

The unresolved inequality is to beat the sum of these charges across a growing range of scales at every large n. Neither a positive net supply nor the needed growth is assumed as a conclusion of the wheel argument.
