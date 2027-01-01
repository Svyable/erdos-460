# Blocking large offsets coprime to 30 with bounded greedy and rough prefixes

**Written auxiliary theorem for Erdős 460.** This argument has not been checked in Lean. It uses the classical prime number theorem. It leaves parts (i) and (iii) open.

In the anchored scan, start with offsets \(0,1\) and accept \(0<d<n\) precisely when \(n-d\) is coprime to every earlier accepted translate. Write \(G(n,B)\) for the reciprocal sum over positive accepted offsets \(d\le B<n\), and \(R(n,B)\) for the subsum with no prime \(p\le d\) dividing \(n-d\).

## Statement

There is an absolute \(T\) such that for every \(B\ge T\) there are arbitrarily large even \(n>B\) satisfying

\[
 R(n,B)<2,\quad G(n,B)<7/3,
 \qquad
 \gcd(t,n)=1,\quad 2P^-(n-t)<t
 \quad\text{whenever }T\le t\le B,\ \gcd(t,30)=1.
\]

Here \(P^-\) is the least prime factor. In particular every prime offset in any shell \([A,2A)\subseteq[T,B]\) has a divisor of its translate strictly below \(A\). This assertion concerns divisibility. Such a divisor need not be the one used by the greedy scan.

One assignment \(r_p\) of residues at all primes works for all cutoffs, realized by requiring \(n\equiv r_p\pmod p\) through \(B\). It has \(r_2=0,\ r_3=r_5=2\), and \(r_p\ne0\) at every odd prime. For \(p>5\) it has \(r_p=1\) except on a possibly infinite set \(E\) satisfying

\[
 J(E)=\sum_{q\in E}\frac{\log q}{q}\le 1/100.
\]

All logarithms are natural.

## Construction

Put \(a=9/20\), \(\eta=1/100\), and take \(T\) sufficiently large as specified below. Initially all residues above 5 are 1. Process all integers \(t\ge T\) coprime to 30 in increasing order. If some prime \(p<t/2\) already satisfies \(r_p\equiv t\pmod p\), leave the assignment unchanged. Otherwise choose a fresh prime \(at<q<t/2\), add it to \(E\), and set \(r_q=t\bmod q\). Each chosen \(q\) is used once. Its new residue is nonzero since \(2<t/q<20/9\).

At any step requiring a new prime, \(t\equiv1\pmod 3\) and \(t\not\equiv 0,2\pmod 5\). Every odd prime dividing \(t-1\) is at most \((t-1)/2\), so it would already block \(t\) if its residue were 1. Consequently

\[
 t-1=u v,\qquad u=2^k3^\ell5^m,\quad k,\ell\ge1,\quad m\ge0,
\]

where \(v\) has prime divisors only in the previously chosen \(E\). This factorization is unique. In particular the new \(q\) does not divide \(t-1\).

Changing \(r_q\) cannot remove the last blocker of an earlier target \(s<t\). The only endangered case is \(q\mid s-1\). If \(s\) needs a blocker beyond 3, then \(6\mid s-1\) because \(s\) is coprime to 6 and avoids residue 2 modulo 3. This would give \(6q\mid s-1\), impossible since \(q>at\). Thus each target stays blocked after its step.

## The cost of all assignments

Let \(U\) be the set of allowed \(u\) above. For each fixed \(v\) coprime to 5, restrict \(u\in U\) by \(1+uv\not\equiv0,2\pmod5\). Then

\[
 \sum_{u\ \mathrm{allowed}}\frac1u\le \frac5{12}.
\]

Indeed when \(m=0\), \(uv\) must be a nonsquare modulo 5, so exactly one parity of \(k+\ell\) is allowed. The two reciprocal sums are \(7/24\) and \(5/24\), by multiplying the even and odd geometric series for the powers of 2 and 3. The terms with \(m\ge1\) add \(1/8\) at most.

Suppose just before a step that \(J(E)\le\eta\). Set \(H=\log(aT)\) and \(P=\prod_{q\in E}(1-1/q)^{-1}\). The finite Euler product and its geometric series give, over all positive \(v\) supported on \(E\),

\[
 \sum_v \frac1v=P,\qquad
 \sum_v \frac{\log v}{v}=P\sum_{q\in E}\frac{\log q}{q-1}.
\]

Since \(q>aT\), we have \(\log P\le 2J(E)/H\) and hence \(P-1\le 4J(E)/H\) for large \(T\).

Charge **all** steps requiring a new prime through the current step to their distinct integers \(t-1\). Each is supported on \(\{2,3,5\}\cup E\) using the set from just *before* the current step. This is why there is no circular assumption on the new cost. Define

\[
 C=\sum_{u\in U}\frac{\log(2u)}u<\infty,\qquad
 \delta(T)=\sum_{\substack{u\in U\\u\ge T-1}}\frac{\log(2u)}u\longrightarrow0.
\]

Convergence follows from the three geometric series and their first moments. Using \(\log t/t\le(\log v+\log(2u))/(uv)\), the terms with \(v=1\) cost at most \(\delta(T)\). The remaining terms give

\[
 \sum_{\text{charged }t}\frac{\log t}{t}
 \le \delta(T)+
 \left(\frac5{12}\frac{e^{2\eta/H}}{1-1/(aT)}+\frac{4C}{H}\right)J(E).
\]

Choose \(T\) so the parenthesis is at most \(0.43\) and \(\delta(T)\le 0.0001\). This is possible because \(5/12<0.43<a\). Each chosen \(q\) costs at most \(a^{-1}\log t/t\). Thus after the current step the total cost is at most

\[
 (0.0001+0.43\eta)/a<\eta.
\]

## Availability and realization

By the [prime number theorem](https://dlmf.nist.gov/27.12), the number of primes in \((at,t/2)\) is asymptotic to \(t/(20\log t)\). Each has weight at least \(2\log(at)/t\). Increasing \(T\) if necessary, their total weight exceeds \(\eta\) for every \(t\ge T\), so the induction always has a fresh prime available. The increasing union of the sets \(E\) has cost at most \(\eta\).

The Chinese remainder theorem realizes the residues through any \(B\) at arbitrarily large even \(n>B\). Every odd \(t\le B\) is coprime to \(n\), since all residues at odd primes are nonzero. The constructed blockers give the least-factor inequality.

## Separate bounds on the two prefixes

For every selected \(1<d\le B\), no prime with residue 1 can divide \(d-1\), since that prime would divide both \(n-d\) and the already selected \(n-1\). The anchor forces \(d\) odd. For the rough sum alone we also have \(d\not\equiv2\) modulo either 3 or 5, since the corresponding prime would divide \(n-d\) and be at most \(d\). For the greedy sum there are two exceptions, 5 and 7. Indeed the first positive selections are 1, 3, 5 and 7. To check this, the only possible shared primes must divide a difference from a preceding selection, including zero. The odd differences from zero here are 3, 5 and 7, none dividing \(n\). The even differences between positive candidates are 2, 4 and 6. For the sole difference 6 we have \(3\nmid n-1\). Here we took \(aT>7\), so \(n\equiv1\pmod7\). After 5 is selected every later offset congruent to 2 modulo 3 conflicts with 5. After 7 is selected every later offset congruent to 2 modulo 5 conflicts with 7. Thus \(d-1=bv\) with \(b=2^k3^\ell5^m,\ k\ge1,\ \ell,m\ge0\) and \(v\) supported on \(E\). For \(v>1\) the total weight is at most \((15/8)(P-1)\), by summing \(1/(bv)\).

For \(v=1\), apart from the two exceptions, we need \(b\not\equiv1\) modulo either 3 or 5. The sum of \(1/b\) over this set is \(4223/3600\). To check the arithmetic, sum over \(k=1,\ldots,4\), \(\ell=0,\ldots,4\), \(m=0,1,2\) with these exclusions. Multiply each surviving \(1/b\) by \(16/15\), additionally by \(81/80\) when \(\ell>0\), and by \(25/24\) when \(m>0\). These factors sum the geometric repetitions preserving both tests. The four subtotals in order of \(k\) are \(319/450,\ 173/900,\ 391/1800,\ 197/3600\). Using \(1/(b+1)\) for just \(b=2,8\) saves \(1/6+1/72\). Hence

\[
 R(n,B)\le 1+\frac{397}{400}+\frac{15}{8}(P-1)<2
\]

for sufficiently large \(T\). For the full prefix add the two exceptional terms and also use the exact weight at \(b=12\). This gives
\[
 G(n,B)\le 1+\frac{397}{400}+\frac15+\frac17-\frac1{156}+\frac{15}{8}(P-1)<\frac73.
\]
The constant before the error is less than 2.329. Both inequalities follow by making \(P-1\) sufficiently small uniformly in the cutoff.

## A bound through every fixed power of the cutoff

For the same endpoints and each integer \(A\ge1\),

\[
 G(n,\min(B^A,n-1))<1+4(A+1).
\]

Indeed, split \(d-1=mw\) for each selected \(d>1\). Put all prime powers with primes at most \(B\) into \(m\) and all remaining prime powers into \(w\). The same argument using offset 1 bounds the sum of reciprocals of all possible \(m\) by \(15e^{2\eta/H}/4<4\). For the possible \(w\le B^A\), the products \(hw\) with \(1\le h\le B\) are distinct because \(h\) is their entire part supported on primes at most \(B\). Writing \(H_j=\sum_{i=1}^j1/i\), we get

\[
 H_B\sum_w\frac1w\le H_{B^{A+1}}\le(A+1)H_B.
\]

The last inequality follows by grouping consecutive blocks of equal length to get \(H_{xy}\le H_x+H_y\). Multiplying the two bounds gives the claim. This uses the same harmonic counting argument as [PolylogExchange](https://github.com/Svyable/erdos-460/blob/main/research/PolylogExchange.md).

Choose the CRT representative between \(\prod_{p\le B}p\) and twice that product. Then \(\log n\sim B\) by the prime number theorem, so every fixed power of \(\log n\) gives a bounded prefix along this one sequence.

## Remaining gap

The blocking condition extends through \(B\), and the weight estimate through \(B^A\) depends on \(A\). To obtain a negative answer to (i) or (iii) from this construction, one would need a uniform bound on the corresponding remaining weight for \(B^A<d<n\) along an unbounded subsequence of these endpoints, for some fixed \(A\). The construction supplies no such bound. A positive answer would have to explain where the remaining weight comes from at these endpoints.
