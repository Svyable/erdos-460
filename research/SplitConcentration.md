# Split concentration for the mixed block product: the target is false, and why

2026-12-07. Written proof candidate, AI-assisted research with Sven Hardy Benson.
Builds on [MixedPrimeComposite.md](MixedPrimeComposite.md) (PR #28) and
[RoughCenteredFluctuations.md](RoughCenteredFluctuations.md) (PR #4).
No Lean certification except for the two small lemmas in
[SplitConcentration.lean](SplitConcentration.lean), no independent referee
review, no novelty claim. This is a density-level fluctuation analysis, NOT a
pointwise result. The original problem https://www.erdosproblems.com/460
remains open in this work.

## 0. The target, and the verdict

For a dyadic block $[D, 2D)$, let $P$ be the prime block sum and $C$ the
composite block sum in the profinite model of #4/#6:

    P = Σ_{p ∈ [D,2D), p prime} I_p/p,     C = Σ_{d ∈ [D,2D), d composite} I_d/d,

with $I_d(X) = 1$ iff $X - d$ avoids every prime $\le d$, $X$ Haar-uniform in
the profinite integers. The target proposed in MixedPrimeComposite.md §6 was

    E|P·C − E[P]·E[C]| ≤ η_D·E[P]·E[C],   η_D → 0,                (★)

at the rate of the conditional-variance bound in RoughCenteredFluctuations.md
§2. **Verdict: (★) is FALSE.** In fact $\eta_D \ge 1/2 - o(1)$: the product
does not concentrate at leading order at all. The proof is five lines of
parity (§1), needs no sieve input, and is exact — not asymptotic. The
conditioning argument of #4 §2 does go through for the *conditional*
covariance and the *conditional* concentration (§§2–4), but it cannot deliver
(★), because the fluctuation that kills (★) lives in the conditional means
themselves, not in the deviations from them (§5). The sharpest next gap is
therefore not split concentration — that road is closed — but a parity-aware
variance budget, or a direct measurement of the odd side (§6).

This is a negative result, stated as one: it removes a wrong target from the
board rather than adding a solution. That is the honest status.

## 1. Parity kills (★): P = 0 half the time

**Theorem (exact, deterministic).** Let $X$ be odd. Then $P = 0$ identically.

*Proof.* Every prime $p$ in the block $[D, 2D)$ is odd (for $D \ge 2$).
If $X$ is odd and $p$ is odd, then $X - p$ is even, so $2 \mid (X - p)$,
and $2 \le p$, so $I_p = 0$. Every term of $P$ vanishes. ∎

The Haar measure of $\{X \text{ odd}\}$ is $1/2$. On that event,
$|P\cdot C - E[P]E[C]| = E[P]E[C]$ exactly (since $P\cdot C = 0$), and
$E[P] > 0$, $E[C] > 0$ (there are primes and composites in every dyadic
block, $D \ge 2$, by Bertrand's postulate, and every $a_d > 0$). Hence

    E|P·C − E[P]·E[C]| ≥ (1/2)·E[P]·E[C],

so no $\eta_D \to 0$ can satisfy (★). In fact $\eta_D \ge 1/2$ for every $D$.

The mechanism is the asymmetry #6 already found from the other side:
primes are (almost) all odd, so the prime offsets live or die together on
$X$'s parity — $P$ is a $0$-or-double variable — while composites are
balanced by parity, so $C$ is stable. The mixed term $M_D$ is therefore a
leading-order object, not a lower-order correction, and its sign question
(#6 §5) is not decided by any decoupling. The Lean file proves the
arithmetic core: for odd $n$ and odd $p < n$, $2 \mid (n - p)$
(`parity_kill`, by `omega`).

## 2. What the conditioning argument DOES give: conditional covariance

Condition on $X \bmod M = a$, where $M = \prod_{p \le Y} p$,
$Y = \lfloor\sqrt{\log D}\rfloor$, as in #4 §1. Write $\mu_P(a) = E[P \mid a]$,
$\mu_C(a) = E[C \mid a]$, $\alpha_d = \prod_{Y<q\le d}(1-1/q)$,
$w_d = \alpha_d/d$. On the block the weights are decreasing with
max/min ratio $\le 4$, and $\alpha_D \ge 1/\sqrt{2D+1}$.

**Theorem (unconditional).** For every $a$,

    |Cov(P, C | a)| ≤ δ_D · μ_P(a)·μ_C(a),   δ_D = O((log log D)/√(log D)) → 0.

*Proof sketch.* Given $a$, an offset $d$ is *live* if $(a-d, M) = 1$;
otherwise $I_d = 0$ a.s. For live $p, d$,
$E[I_p I_d \mid a] = \alpha_p\alpha_d R(p,d)$ and
$E[I_p \mid a]E[I_d \mid a] = \alpha_p\alpha_d$, where
$R = \prod_{Y<q\le\min(p,d)} r_q$ with $r_q = q/(q-1)$ if $q \mid (p-d)$
and $r_q = 1 - 1/(q-1)^2$ otherwise. Hence $R - 1 \le \tilde F(|p-d|) - 1$
with $\tilde F(t) = \prod_{q>Y, q\mid t}(1+1/(q-1))$, and
$R - 1 \ge -\sum_{q>Y} 1/(q-1)^2 \ge -2/Y$. The divisor expansion
$\tilde F(t) - 1 = \sum_{a\mid t, a>1} c(a)$,
$c(a) = \prod_{q\mid a} 1/(q-1)$, gives
$\sum_a c(a)/a \le \exp(1/Y) - 1$. The pair count is where the composite
side saves us: for fixed $p$, the number of *composite* $d$ with
$a \mid (p-d)$ is at most $D/a + 1$ — composites are dense, so no sieve
input is needed. Summing,
$\sum_{p,d} w_p w_d(\tilde F - 1) \le \bar w^2 \cdot (\#\text{live } p)
\cdot D \cdot (\exp(1/Y)-1) + \text{negligible}$, and dividing by
$\mu_P(a)\mu_C(a)$ gives $\delta_D = O((\log\log D)/\sqrt{\log D})$.
The lower side contributes at most $2/Y$. ∎

So the divisor-expansion half of the #6 §6 sketch is correct: conditional on
the small residues, the mixed correlation is lower-order. The sketch's error
was the next step — see §5.

## 3. Conditional concentration around conditional means (conditional on BT)

**Theorem (conditional on the Brun–Titchmarsh input below).** With
$\mu_P(a), \mu_C(a)$ as above,

    E|P·C − μ_P(a)·μ_C(a)| ≤ η_D · E[μ_P(a)·μ_C(a)],
    η_D = O((log log D)^{1/2}·(log D)^{-1/4}) → 0,

i.e. #4 §2's rate up to a $\sqrt{\log\log D}$ factor.

*Proof sketch.* Decompose
$P C - \mu_P\mu_C = (P-\mu_P)(C-\mu_C) + \mu_C(P-\mu_P) + \mu_P(C-\mu_C)$.
The composite piece follows #4 §2 directly (composites are dense:
$h_C \approx h$, same rate). The mixed piece is §2. The prime piece is
the only one needing an input: the off-diagonal
$\sum_{p\ne p'} w_p w_{p'}(\tilde F - 1)$ needs the prime-pair count
$N_a = \#\{(p,p') : a \mid (p-p')\}$. The dense bound
$N_a \le \pi_D(D/a + 1)$ is too weak by exactly a $\log D$ factor (it
counts all integers, but only a $1/\log D$ fraction are prime).
The input that fixes it is the Brun–Titchmarsh upper bound
(Montgomery–Vaughan form): for $1 \le q < x$, $(r,q)=1$,
$\pi(x; q, r) < 2x/(\varphi(q)\log(x/q))$. Applied per residue class it
gives $N_a \ll \pi_D \cdot D/(\varphi(a)\log D)$ for $a \le D^{1/2}$
(trivial bound $D/a+1$ for $a > D^{1/2}$, whose contribution is negligible),
and the key point is $\sum_a c(a)/\varphi(a) \le \exp(2/Y) - 1 = O(1/Y)$,
because $c(a)/\varphi(a) = \prod_{q\mid a} 1/(q-1)^2$. The diagonal is
$\sum w_p^2 \le \bar w\,\mu_P(a)$, negligible. Assembling via
Cauchy–Schwarz gives the stated $\eta_D$. ∎

**Status of the input.** Brun–Titchmarsh is a standard cited sieve bound,
not proved here; everything else in §§2–3 is proved with #4's machinery.
Note the input is an *upper* bound only — no lower-bound sieve, no
Bombieri–Vinogradov averaging, is needed. (A lower-bound sieve would be
needed for a per-class prime count $h_P \gg h/\log D$; the argument above
avoids per-class counts by working with the total block sums.)

## 4. Removing the conditioning — for the covariance, not the product

The conditional means themselves are well-behaved in the aggregate:
$E_a[\mu_P(a)] = E[P]$, $E_a[\mu_C(a)] = E[C]$, and
$\mathrm{Cov}_a(\mu_P, \mu_C) = o(E[P]E[C])$ — the between-class covariance
is small, because the even/odd composite weight imbalance in one block is
only an alternating sum of a slowly varying sequence, of order
$\alpha_D/D$. (For the composite mean alone, #4 §3's interlacing gives
$|\mu_C(a) - E[C]| \le \varphi(M) w_D \le D^{-3/4}$.) Hence the
*unconditional* block covariance satisfies
$|\mathrm{Cov}(P, C)| \le (\delta_D + o(1))\,E[P]E[C]$.
But this does **not** imply (★): covariance is not $L^1$ concentration,
and the $L^1$ distance is dominated by the fluctuation of the conditional
means, which is $O(1)$ relative — §5.

## 5. Why (★) fails even though §§2–4 hold: the fluctuation is in the means

The #6 §6 sketch implicitly assumed $E|P - \mu_P(a)| \le \eta\,\mu_P(a)$
with $\eta \to 0$. That is false, and the reason is the same parity fact
as §1, one level deeper. The conditional mean $\mu_P(a)$ is $0$ for odd $a$
and $\approx 2E[P]$ (up to an $O(1)$ factor varying with $a$'s small-prime
pattern) for even $a$. So

    E|P - \mu_P(a)| is small, but E|\mu_P(a) - E[P]| ≈ (1/2)·E[P],

and the triangle inequality
$E|P - E[P]| \le E|P - \mu_P(a)| + E|\mu_P(a) - E[P]|$ is tight on the
second term. The prime sub-sum does not concentrate on its own scale:
its relative standard deviation tends to a positive constant (about
$0.2$–$0.5$, from the $\prod_{q}(1-1/(q-1)^2)$-type Euler factors over the
small-prime residue pattern, plus the parity $0$-or-double effect).
By contrast the whole block $B = P + C + 1$ concentrates, because the
composite half — which carries almost all the mass — is parity-balanced.
The conditioning argument controls deviations *within* a residue class;
it cannot control the *choice* of class, and for the prime sum the class
choice is the whole story.

## 6. Sharpest next gap (revised)

Split concentration is closed as a target. The live directions are:

1. **Parity-aware variance budget.** Track $(P, C^{\mathrm{odd}},
   C^{\mathrm{even}})$ jointly with their parity-conditional means instead
   of the single split $(P, C)$. The budget's leading order is carried by
   the parity modulation; the within-class estimates of §§2–3 are the
   inputs. Concretely: prove
   $E|P\cdot C^{\mathrm{odd}} - E[P\cdot C^{\mathrm{odd}} \mid X
   \text{ even}]| \le \eta\,E[P\cdot C^{\mathrm{odd}} \mid X \text{ even}]$
   *conditionally on $X$ even* — the parity factor is removed, and the
   remaining fluctuation is the $\approx 0.2$ across-$a$ effect of §5,
   which is the next thing to understand (it does not vanish, so even
   this needs a constant-factor, not $o(1)$, formulation).
2. **Measure the odd side** (#6 §5(b)). Determining the sign of $M_D$ is
   equivalent to beating the divisor-expansion bound on the odd side by a
   constant factor. The odd–odd correlation $\rho \ge 1.32$ is exact; what
   is missing is an upper bound on the odd side that is sharp enough to
   compare with the exactly-known even annihilation
   $-m_D^P \cdot m_D^{C,\mathrm{even}}$.
3. **Do not re-propose (★).** Any future split-concentration claim must
   state its centering ($\mu_P(a)$ vs $E[P]$) explicitly; the two differ
   by $O(1)$ relative for the prime part, and that difference is the
   content of §1.

## Verification and scope

* §1 is exact: parity + Haar measure $1/2$. No asymptotics, no unproved
  input. The Lean file proves the parity step (`parity_kill`).
* §2 is proved with #4's machinery + the dense composite pair count; no
  sieve input. The mean-zero identity behind the divisor expansion,
  $E[r_q] = 1$, is the second Lean lemma (`mean_zero_identity`): in
  cross-multiplied form, $(q-1) + (q-2)(q-1) = (q-1)^2$ for $q \ge 2$,
  i.e. $1/(q-1) + (q-2)/(q-1) = 1$.
* §3 is conditional on Brun–Titchmarsh as stated; the rest of its proof
  is #4's machinery. It is written-only, not Lean-checked, not
  independently refereed.
* §§4–6 are consequences of §§1–3 plus #4 §3 and #6 §§3–5.
* Everything is written-only except the two Lean lemmas. No novelty
  claim; the random residue sieve model is Banks–Ford–Tao,
  https://arxiv.org/abs/1908.08613.
