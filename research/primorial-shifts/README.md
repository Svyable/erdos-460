# Robust backward prime packets for Erdős 460(iii)

**Status:** finite statements replayed on Lean 4.36.0 and Mathlib fc4f59e; analytic
corollary below is a written argument only, not a resolution or priority claim.

## Starting point and what changes

The target is `Erdos460.ProblemSpec.RoughDiverges true`, an eventual lower
bound at **every** endpoint. Write the endpoint as `n=P-h`. A prime
`p>h` with `p<P` proposes offset `d=p-h`, whose translate is `P-p`.
A small prime `q≤d` that divides `P` cannot kill it: if it also divides
`P-p`, it divides `p`, contrary to `q<p`. Thus only missing small
primes matter, and each forbids just one residue class of prime probes.
The finite packet theorem injects these probes into the actual rough set.

Parity is a hard boundary. If `P` is odd then all odd prime probes die
as soon as `d≥2`. Multiplication by a complementary factor repairs
individual probes, but then `d=ap-h<p` forces `(a-1)d<h` for `a>0`.

## Written corollary: boundedly many missing primes are allowed to move

Fix an integer `k≥0` and `0<alpha<1`. Uniformly over all even centres
`P>y` for which at most `k` primes up to `y` fail to divide `P`, and
all integer shifts `1≤h≤exp((log y)^alpha)`, the rough sum at `P-h`
restricted to offsets at most `y` tends to infinity as `y→∞`.
In fact a lower bound is `c_k (1-alpha) log log y - O_(k,alpha)(1)`.

Proof. Let `A=ceil(2 exp((log y)^alpha))+1` and use only primes in
`[A,y]`. All have `p>2h`. Let `D_k` be the product of
`(q-2)/(q-1)` over the first `k` odd primes (empty product 1).
Choose a fixed integer `Q≥3` so large that `4k/(Q-1)≤D_k/2`.

First exclude the one forbidden nonzero residue `P mod q` for each
missing prime `q≤Q`. These are odd, since `P` is even. The Chinese
remainder theorem gives an allowed fraction at least `D_k` among
reduced residue classes of the fixed modulus product. Mertens' theorem
for arithmetic progressions gives allowed prime mass at least
`D_k L-O_Q(1)`, where `L=log log y-log log A`. The error can be taken
uniform over subsets and residues because the possibilities for fixed
`Q` are finite.

Next discard probes in a forbidden progression for a missing prime
`Q<q≤sqrt(A)`. For `t≥A`, Brun–Titchmarsh bounds its prime count by
`2t/((q-1) log(t/q)) ≤ 4t/((q-1) log t)`. Partial summation, dropping
the nonpositive lower boundary term, bounds lost mass by
`4(L+1/log y)/(q-1)` for this prime. Sum over at most `k` such primes.

For any remaining missing prime `q>sqrt(A)`, ignore primality.
The first eligible integer in its progression is at least `A` and
the others are spaced by `q). Their reciprocal sum is at most
`1/A+q^(-1)log(1+y/A)`, uniformly `o(1)` in this range. There are
at most `k` such primes.

Thus the surviving prime mass is at least `(D_k/2)L-O_(k,alpha)(1)`.
Every surviving probe has weight `1/(p-h)≥1/p`; different primes
give different offsets. Finally `L=(1-alpha)log log y-O_alpha(1)`.
This excludes the specified growing backward windows, but does not
show that every large integer lies in one of them.

Inputs: [Williams, *Mertens' Theorem for Arithmetic Progressions*](https://people.math.carleton.ca/~williams/papers/pdf/057.pdf),
and [Montgomery–Vaughan, *The large sieve*](https://www.cambridge.org/core/journals/mathematika/article/abs/large-sieve/2B0269C6D6662EED351C6C06AA8D62ED).
