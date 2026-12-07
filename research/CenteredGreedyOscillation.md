# Two-sided unbounded centered oscillation in the full greedy sum

**Written proof.** For either greedy convention of Erdős #460, let W_b(n) be the total from offsets 1≤d<n and put c=e^(−γ). Then

    liminf [W_b(n)−c log log n] = −∞,
    limsup [W_b(n)−c log log n] = +∞.

More strongly, for every fixed real T>0, each set where the centered value is >T or <−T has positive lower natural density. The pointwise divergence of W_b itself is not decided: an arbitrarily large downward deviation from a divergent center does not make W_b bounded.

The proof uses the [fixed-residue means](FullRoughResidueMeans.md), the [bounded dyadic second moment](FullVarianceLogShells.md), Li's [pointwise charging certificate](https://arxiv.org/html/2606.17955v2#S3), and the repository's [finite forcing lemma](ElementaryProper.md#2-opposite-direction-proper-limsup-is-infinite-in-both-conventions).

## 1. A uniform bound for the conditioned high tail

Fix a finite integer shift s, here only 0,1,2, and let P_y be the product of primes at most y. Write V(y)=Π_(p≤y)(1−1/p). For integers d define

    w_y(d)=1_{gcd(d−s,P_y)=1}/V(y).

For either cutoff t_d=d or d/(2 log d) (in its valid range), write v_d=V(t_d)/d. For y→∞ uniformly over these shifts and cutoffs,

    Σ_(d>y²) (w_y(d)−1) v_d = O(1).

Here the sum converges, by periodic bounded discrepancy for fixed y and monotonicity of v_d. For the uniform estimate, put A(D)=Σ_(d≤D)(w_y(d)−1) and u=log D/log y. For D≥y² the [rough-number estimate in Li (2.2)–(2.4)](https://arxiv.org/html/2606.17955v2#S2) and quantitative Mertens give

    |A(D)| ≪ D [ρ(u)+1/log y] + O_s(log y),

where ρ is the nonincreasing integrable Dickman function on u≥2. The shift changes the unnormalized count by O_s(1). Indeed the main density is ω(u)/(V(y)log y)=1+O(ρ(u)+1/log y). In a dyadic block (D,2D], summation by parts against decreasing v_d≪1/(d log d) bounds the discrepancy by

    ≪ [ρ(log D/log y)+1/log y]/log D + (log y)/(D log D).

Sum these blocks from y² to Z=(ceil(y)+1)^ceil(y). The first terms are bounded by comparison to the integral of ρ(u)/u; the second by (log log Z)/log y=O(1). Beyond Z use |A(D)|≤P_y, the exact period bound (each full period contributes zero, and the nonnegative weights sum to P_y over a period). Those blocks cost O(P_y/(Z log Z)). This proves the uniform estimate.

For the self-rough cutoff there is also

    Σ_(y<d≤y²) (w_y(d)−1) v_d = O(1).

Indeed V(d)≪1/log d and the unweighted number of admissible d per dyadic block (D,2D] is O(D/log y) by Li's uniform interval sieve, as the block length is at least y. Mertens gives 1/V(y)≪log y, and summing the positive and negative contributions over these blocks costs O(Σ 1/log D)=O(1).

## 2. Downward excursions: let the first selection reserve the small primes

Take n≡1 mod P_y. Offset 1 is selected in both conventions and its translate n−1 is divisible by every p≤y. For a selected offset d>1 this forces gcd(d−1,P_y)=1. Hence offsets d≤y+1 can contribute only 1 and 2, and total selected weight through d≤y² is O(1), since in the remaining dyadic blocks the same uniform interval sieve bounds the count by O(D/log y). This step uses a deterministic restriction on the offsets and does not divide by V(y).

Li's charging bound applied to just the selected offsets beyond y² gives W_b(n)≤O(1)+U_{>y²}(n), with absolute implied constants. To see the localization, a selected translate with a prime factor p≤d/(2 log d) pays at most its prime-label cost 1/(p log p), with disjoint labels across selected translates. The other selected offsets are already counted by the relaxed rough tail. Omitting the prefix cannot increase the charging cost.

For y large, t_d>y throughout d>y². Apply the fixed-residue mean formula to U and subtract its finite prefix through y². The result on N<n≤2N, n≡1 mod P_y, is

    E U_{>y²} = c log log N + C_U − Σ_(d≤y²) V(t_d)/d
                       + Σ_(d>y²) (w_y(d)−1) v_d + o_y(1)
                = c log log N − c log log y + O(1) + o_y(1),

where the first sum is c log log(y²)+O(1) and §1 handles the second. Therefore the conditional mean of W_b−c log log n is at most −c log log y+O(1)+o_y(1). Hold y fixed while N→∞; only afterwards increase y.

## 3. Upward excursions: add forced proper offsets

Take s=0 without offset zero or s=2 with offset zero. On n≡s mod (y+3)!, the finite forcing lemma selects every d=p+s for odd p≤y, all proper. Their sum is log log y+O(1) by the ordinary prime reciprocal sum, since replacing 1/p with 1/(p+s) costs a summable difference.

The full self-rough contribution to the same progression is given by the fixed-residue mean formula. Its initial conditional mass through d≤y+3 is O(1): except for at most a fixed number of d with d−s≤1, a prime p dividing d−s satisfies p≤d and is already fixed to divide n−d. The radical of (y+3)! is exactly P_(y+3), so the conditional weights depend only on these small primes, even when the integer progression fixes higher powers too. The two uniform tail estimates of §1 give

    E L = c log log N − c log log y + O(1) + o_y(1).

These rough offsets are forced and disjoint from the proper ones. Consequently the conditional mean of W_b−c log log n is at least (1−c) log log y+O(1)+o_y(1) on this second progression. The constants O(1) in the two displayed drift bounds do not grow with y.

For the self-rough sum alone, take instead the progressions n≡0 and n≡−1 mod P_y. Through d<y the corresponding retained offsets are just d=1, or the offsets for which d+1 is prime, respectively: a composite d+1 has a prime factor ≤d. Both statements are exact modulo P_y. Section 1 and the fixed-residue formula give conditional centered means −c log log y+O(1) and (1−c) log log y+O(1). Thus the same centered two-sided excursions hold also for L itself; every subsequential joint law with the profinite residue has unbounded marginal support on both sides by these unbounded conditional means.

## 4. From conditional means to positive lower density

Fix T>0. Choose y making the appropriate conditional mean at least 2T in the desired sign (with room for the o_y(1) term). The dyadic second moment of the centered W_b is bounded by an absolute constant; restricting to a fixed progression amplifies it by only a fixed factor O(Q). If a signed variable Z has E Z≥2T and E Z²≤M, then

    T ≤ E[Z 1_{Z>T}] ≤ √(M · Pr(Z>T)).

Thus each sign occurs on a fixed positive proportion of the chosen progression on every sufficiently large dyadic interval. A dyadic interval (floor(N/2),2 floor(N/2)] already yields positive lower density in prefixes up to N. This neither identifies a single limiting law for the full centered W_b nor gives a quantitative density that is uniform in T.

**Finite regression:** `node research/primorial-oscillation-check.mjs` checks the early reservation and finite odd-prime forcing in translated positive integers using exact gcd and BigInt. It does not verify the analytic estimates or substitute for their hypotheses. This note is not Lean-checked or externally refereed.
