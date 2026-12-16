# Prime and composite fluctuations in the rough truncated sum

This corrects the asymptotic analysis in the [previous pinned note](https://github.com/Svyable/erdos-460/blob/2bab3675fac08b85d5d1ce24bd184ed4f366b0a2/research/MixedPrimeComposite.md). The estimates here are for the **profinite model**, not pointwise divergence for Erdős #460.

Let \(X\) be Haar-uniform in the profinite integers, \(I_d=\mathbf{1}_{X-d\text{ avoids primes }\le d}\), \(a_d=\mathbb E I_d\), and \(w_d=a_d/d\). Write \(P_D=\sum_{p\le D}I_p/p\) over prime offsets, \(C_D=\sum_{d\le D,\ d\text{ composite}}I_d/d\), and \(R_D=1+P_D+C_D\). Write \(\bar R_D=R_D-\mathbb E R_D\). The mixed term is \(M_D=\operatorname{Cov}(P_D,C_D)\).

## Corrections

- The prime mean converges: \(\mathbb E P_D\to\sum_p a_p/p<\infty\). Mertens' product bound gives \(a_p\ll1/\log p\); Chebyshev's prime-count bound gives \(O(j^{-2})\) for the mean in the block \([2^j,2^{j+1})\). The earlier \(\log\log\log D\) asymptotic is false.
- The exact pair factor includes **only primes up to the smaller offset**. For \(2\le u<v\) and equal parity it equals \(2H(u)\prod_{q\mid(v-u),\,2<q\le u}(1+1/(q-2))\), where \(H(u)=\prod_{2<q\le u}(1-1/(q-1)^2)\); for opposite parity it is zero. Omitting the upper bound is only an upper estimate, and a nontrivial correction factor need not be at least \(4/3\).
- For odd prime offsets and even composites, the exact negative covariance is minus the product of their mean masses, using the **odd** prime mean on that side. The special offset \(2\) contributes \((\mathbb EC_D^{\rm even}-\mathbb EC_D^{\rm odd})/4\), which converges: the full even-minus-odd sum from \(2\) converges by decreasing \(w_d\), and removing prime offsets alters it by a convergent series. The old growth claim is withdrawn. None of these individual sign facts gives the sign of \(M_D\).

## Unconditional replacement: the mixed covariance has a finite limit

For every consecutive block \([L,U]\), the variance of \(B=\sum_{d=L}^U I_d/d\) is at most \(\frac14\sum_{d=L}^U d^{-2}\). Here is the extension of the [prefix-sign argument](https://github.com/Svyable/erdos-460/blob/1f95c28c4c220acac04145057f8497ddf864721a/research/PeriodVarianceRowSign.md) to arbitrary initial cutoffs. For each row \(a\) the normalized covariance against \(a+h\) is \(\rho_a(h)-1\), where
\[
\rho_a(h)=\prod_{p\le a}\frac{p(p-2+\mathbf1_{p\mid h})}{(p-1)^2}.
\]
Expansion has nonnegative coefficients of divisibility indicators. Summing up to \(H\) replaces each indicator for \(d\mid h\) by \(\lfloor H/d\rfloor\le H/d\); the product of mean local factors is exactly one. Thus every prefix of the row sums to at most zero. In a consecutive block the later offsets are precisely \(h=1,\ldots,U-a\), and their weights \(w_{a+h}\) decrease. Summation by parts gives a nonpositive weighted row. Only the diagonal remains in the upper bound, and each indicator variance is at most \(1/4\).

This proves that the centered \(\bar R_D\) has an \(L^2\) limit \(\bar R_\infty\) with error \(O(D^{-1/2})\). Next let \(Q\) be the prime subsum in any full or incomplete dyadic block \([2^j,2^{j+1})\), and \(B\) its consecutive full-offset sum over the same interval. Pointwise \(0\le Q\le B\), so
\[
\|Q\|_2^2 \le \mathbb E[QB] \le (\mathbb E Q)(\mathbb E B)+\|Q\|_2\sqrt{\operatorname{Var}B}.
\]
Here the means are \(O(j^{-2})\) and \(O(j^{-1})\) respectively by the preceding bound and Mertens' product estimate. The variance bound gives \(\sqrt{\operatorname{Var}B}=O(2^{-j/2})\). Solving the quadratic inequality yields \(\|Q\|_2=O(j^{-3/2}+2^{-j/2})\). Summing over complete and incomplete tail blocks via Minkowski shows \(P_D\to P_\infty\) in \(L^2\) with error \(O((\log D)^{-1/2})\).

Since \(C_D-\mathbb EC_D=\bar R_D-(P_D-\mathbb EP_D)\), this gives
\[
M_D=\operatorname{Cov}(P_\infty,\bar R_\infty-P_\infty)+O((\log D)^{-1/2}).
\]
The negative odd-prime/even-composite block is asymptotic to \(-\tfrac12 e^{-\gamma}(\mathbb E P^{\rm odd}_\infty)\log\log D\): Mertens and summation give \(\mathbb E C_D \sim e^{-\gamma}\log\log D\), and the bounded parity difference splits the leading term equally. The \(p=2\) block is bounded. Boundedness of \(M_D\) therefore proves that the positive odd-prime/odd-composite block has the opposite leading term, with **the same coefficient**. The mixed double series is not absolutely convergent.

In particular the mixed covariance is bounded and \(M_D=o((\mathbb E P_D)(\mathbb E C_D))\). This is convergence in the model, **not** a sign determination or a pointwise result for #460.

Verification: the existing pinned Lean prefix lemma is an input to the written block argument. The companion file checks the quadratic norm bound; the probabilistic limit argument is written, not end-to-end Lean or externally reviewed. No priority claim.
