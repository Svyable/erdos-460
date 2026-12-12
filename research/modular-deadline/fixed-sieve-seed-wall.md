# Fixed-depth harmonic seeds fail in the anchor-only conflict dual

**Status:** written finite arithmetic proof, with an elementary asymptotic corollary. No Lean proof of this statement is claimed. This is an obstruction to a specified certificate family, not a resolution of Erdos #460.

## Precise statement

Fix a positive integer \(M\), and fix a prime \(q\) with \(q\nmid M\). Squarefreeness of \(M\) is unnecessary. Write \(\varphi(M)\) for the number of residues coprime to \(M\), with \(\varphi(1)=1\).

Let \(n\) be prime and put
\[
V_n=\{1,\ldots,n-2\},\qquad
R_n=\{a\in V_n:\gcd(n-a,M)=1\},
\]
\[
H_n=\sum_{a\in V_n}\frac1a,\qquad
F_n=\sum_{a\in R_n}\frac1a.
\]
For any scalar \(t\ge0\), take row weights
\[
\lambda_a=\begin{cases}t/a,&a\in R_n,\\0,&a\notin R_n.\end{cases}
\]
Allow arbitrary nonnegative penalties \(\mu_e\) on unordered conflict edges
\[
e=\{b,c\}\subseteq V_n,\quad b\ne c,\quad
\gcd(n-b,n-c)>1.
\]
Let \(P=\sum_e\mu_e\). Assume the conflict-dual capacity inequality holds at **every** \(c\in V_n\):
\[
\sum_{\substack{a\in V_n\\c\le a\\\gcd(n-c,n-a)>1}}\lambda_a
\le \frac1c+\sum_{e\ni c}\mu_e. \tag{C}
\]

Define
\[
\kappa=\frac{\varphi(M)}{8q^2M}.
\]
If
\[
n\ge4qM\qquad\hbox{and}\qquad \kappa n\ge2H_n,
\]
then every such feasible choice satisfies
\[
\boxed{\quad
\sum_a\lambda_a-\sum_e\mu_e
=tF_n-P
\le\frac{8q^2M}{\varphi(M)}\frac{H_n^2}{n}.
\quad} \tag{1}
\]
Consequently, for fixed \(M,q\), the supremum of the net certificate value in this family tends to zero along **every sufficiently large prime endpoint**. Adding the terminal term \(1/(n-1)\) does not change that conclusion.

## Proof

### 1. All stated columns are eligible for the anchored process

Since \(n\) is prime, every \(1\le c<n\) satisfies \(\gcd(n,c)=1\). Thus every element of \(V_n\) is anchor-compatible. The terminal offset \(n-1\), whose translate is \(1\), is excluded and handled separately.

### 2. Sum capacities over a single prime class

Set
\[
C_q=\{c\in V_n:q\mid n-c\},\qquad
W_q=\sum_{c\in C_q}\frac1c,
\]
and, for \(a\in C_q\), set
\[
k_q(a)=\#\{c\in C_q:c\le a\}.
\]
Let
\[
A_q=\sum_{a\in R_n\cap C_q}\frac{k_q(a)}a.
\]
For each \(a,c\in C_q\) with \(c\le a\), the gcd in (C) is at least \(q\). Therefore summing the left side of (C) over \(c\in C_q\) contributes at least \(tA_q\). Every omitted contribution is nonnegative.

The reciprocal costs on the right sum to \(W_q\le H_n\). Each conflict edge has two distinct endpoints, so its penalty is counted zero, one, or two times in this column sum. Hence the total incident penalty contribution is at most \(2P\). We obtain
\[
tA_q\le W_q+2P. \tag{2}
\]

### 3. Lower-bound the incidence moment without an average

Consider integers
\[
1\le k\le T:=\left\lfloor\frac{n}{2q}\right\rfloor,
\qquad \gcd(k,M)=1,
\]
and put \(a=n-qk\). These rows satisfy:

1. \(a\ge n/2\), while \(qk\ge q\ge2\) gives \(a\le n-2\). Thus \(a\in V_n\).
2. \(q\mid n-a\), so \(a\in C_q\).
3. Because \(q\nmid M\), the condition \(\gcd(k,M)=1\) implies \(\gcd(qk,M)=1\). Thus \(a\in R_n\).

Since \(n\ge4qM\), we have \(n>q\). The primality of \(n\) gives a residue \(r=n\bmod q\) with \(1\le r\le q-1\). Consequently,
\[
k_q(a)=\left\lfloor\frac{a-r}{q}\right\rfloor+1
>\frac aq-1.
\]
Since \(a\ge n/2\ge2q\),
\[
\frac{k_q(a)}a
\ge\frac1q-\frac1a
\ge\frac1{2q}. \tag{3}
\]

Each complete block of \(M\) consecutive positive integers contains exactly \(\varphi(M)\) integers coprime to \(M\). Therefore the number of the displayed \(k\)'s is at least
\[
\varphi(M)\left\lfloor\frac TM\right\rfloor
=\varphi(M)\left\lfloor\frac{n}{2qM}\right\rfloor.
\]
The floor identity uses that \(M\) is a positive integer. As \(n/(2qM)\ge2\), we have \(\lfloor x\rfloor\ge x/2\), and the count is at least
\[
\frac{\varphi(M)n}{4qM}.
\]
Together with (3), this proves the exact finite bound
\[
A_q\ge\frac{\varphi(M)n}{8q^2M}=\kappa n. \tag{4}
\]
The counting argument also applies to \(M=1\): every integer is coprime to \(1\), and each block has length one and contains \(\varphi(1)=1\) admissible integer.

### 4. Optimize over every scalar and every penalty assignment

By assumption, (4), and \(F_n\le H_n\),
\[
A_q\ge\kappa n\ge2H_n\ge2F_n.
\]
Also \(A_q>0\). Nonnegativity of penalties and (2) give
\[
P\ge\max\left(0,\frac{tA_q-W_q}{2}\right).
\]
There are two cases.

* If \(t\le W_q/A_q\), then
  \[
  tF_n-P\le tF_n\le\frac{F_nW_q}{A_q}.
  \]
* If \(t\ge W_q/A_q\), then
  \[
  tF_n-P\le\frac{W_q}{2}+t\left(F_n-\frac{A_q}{2}\right)
  \le\frac{F_nW_q}{A_q},
  \]
  because the coefficient of \(t\) is nonpositive.

Thus, for every feasible scalar and penalty assignment,
\[
tF_n-P\le\frac{F_nW_q}{A_q}
\le\frac{H_n^2}{\kappa n},
\]
which is (1).

### 5. Pointwise asymptotic corollary

The elementary bound \(H_n\le1+\log(n-2)\) shows that, for fixed \(M,q\), both finite hypotheses hold for every sufficiently large prime \(n\), and that the right side of (1) tends to zero. There is no average over endpoints or residue classes. The complete-block count in step 3 is a deterministic count at each individual endpoint.

## Exact scope and escape routes

The proof applies to harmonic weights after removing any fixed finite set of prime divisibility classes: take \(M\) to be the product of those primes. It permits arbitrary endpoint-dependent scalar \(t\) and arbitrary valid nonnegative conflict penalties.

It does **not** apply automatically when potential owner columns have first been restricted by stronger necessary conditions, such as all-prime deadlines. For example, at an odd prime endpoint the deadline for prime \(2\) is \(1\), so the all-prime deadline slot filter deletes every odd column except \(1\). Summing capacities over all odd columns is then unavailable. The separate endpoint \(3771\) shows that the deadline-filtered cover relaxation still has an equality gap; it does not reinstate the hypotheses of this seed obstruction.

The theorem also does not address \(M=M(n)\) growing without the stated finite inequalities, nonuniform row weights, or certificates constructed from the actual history. It neither bounds the true \(S(n)\) above nor excludes pointwise divergence of stronger certificate families.
