# Where the mass expires in Erdős 460

[DeepBlocks.lean](DeepBlocks.lean) uses the actual Mathlib definitions in
[ProblemSpec](../ProblemSpec.lean). Both pointwise questions remain open.
The prime supply proof follows the argument in UnboundedRejectedLoss.lean.
Prior inputs include the shift observation in RoughShiftTransport.lean
and the one-step accounting in forced-expiry.

## Sum at one endpoint

For a mark m > 1 put p = least prime factor of m. Its last rough
endpoint is T−1 where T = m+p. At a fixed n it contributes precisely when
m < n < T. For each pair (T,p) test p < T and minFac(T−p) = p as well.
Any finite set of passing pairs contributes at least the following lower
bound to the rough sum at n, and therefore to both greedy sums.

    Σ 1/(p−(T−n))

Indeed two rows giving the same mark have the same least prime and hence
the same T. This is cumulative. The unit mark has no expiry and is omitted.
All rough marks other than 1 are covered if one takes all rows, since
T ≤ 2m < 2n. This last exhaustion observation is a written converse.

## One time can carry arbitrarily much mass

Fix real C, block length L, lower offset cutoff B, height K, and any
function k from naturals to naturals. The theorem deep_blocks produces
A > K+L and M > 0 such that at **every** T = A+jM, j ≥ 0, a single set
of marks works for **all** n in [T−L,T). All their offsets exceed B,
their weight exceeds C, and each mark of least prime p has exact
p-adic valuation k(p)+1. This implies at least that many prime factors
with multiplicity. It does not prescribe the total number.

Choose primes p ≥ B+L+2 with reciprocal sum above C and maximum at most Y.
Simultaneously for all primes q ≤ Y impose

    T ≡ q + q^(k(q)+1)  mod q^(k(q)+2).

Thus q divides T. No smaller prime can divide T−p since it would divide p.
The mark T−p is rough throughout the block, paying at least 1/p.
The construction also realizes arbitrarily many disjoint valuation classes
at once. In the finite supply argument choose successive disjoint prime
sets with sum above the requested mass for each class, prescribe the
exponents on their union, and run the same wheel. This refinement is
a written consequence of the construction.

## Where one time fails

Take H = 4^k, k ≥ 1, n = primorial(H). At **every** expiry time T
the total weight excluding offset 1 is at most 1/k (expiry_cap).
Otherwise stated, to collect weight above C beyond offset 1 requires
more than kC distinct times.

Every participating offset a > 1 exceeds H since a small prime dividing a
would divide n and n−a. Each p > a divides T and T ≤ 2(n−a) < 2n.
For s such primes their product is bounded by T, giving

    4^(ks) ≤ T < 2n ≤ 2·4^H < 4^(H+1).

Hence ks ≤ H and the sum is at most s/H. This obstruction is uniform
in T and directly limits the preceding construction.

## Exact remaining implication

Fix any residue r and any sequence of positive moduli D(i), for example
r = 2 and D(i) = primorial(i). By sparse_iff, rough divergence is
equivalent to the following statement.

For every C and I there exist i ≥ I and K such that **all** t ≥ K
in the chosen class modulo D(i) carry rough weight above C from
offsets strictly greater than D(i).

One direction discards at most D(i) initial terms. In the other direction
move n forward to such a t by at most D(i). The retained marks all lie
strictly below n, remain rough and have at least their old weights at n.
Thus one counterexample n of mass ≤ C simultaneously bounds those tails
for every modulus at its next representative. The strict boundary matters
at t=9, D=4, n=5, m=5.

For a fixed D the periodic blocks above can hit every residue with large
tail by taking L ≥ D and B ≥ D. This gives recurring successes, whereas
sparse_iff needs eventual success on a whole class. The universal lower
bound over that class remains missing. A proof would give (i) through
ProblemSpec.full_yes_of_rough_yes. There is no converse claimed for (i).
