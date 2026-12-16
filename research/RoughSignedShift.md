# Rough weight across a signed primorial shift

Let R(N) be the actual forced rough reciprocal sum with 1 ≤ d < N, counting
the translated unit. Write P for the product of primes at most Y. Fix h ≥ 1.

**Lean scope.** Moving P right by h can only delete old tail survivors
(after subtracting h from the new offsets). A deletion at old offset a
has a witness prime a+j dividing P+j with 1 ≤ j ≤ h. Moving left can
only add survivors on the common tail. A new survivor at offset a−h
has a witness prime a−j dividing P−j with 0 ≤ j < h. For the left shift,
on 2h < a ≤ Y, the new offset a−h is rough if and only if a is prime.
The corresponding finite reciprocal sum equals exactly the shifted
prime harmonic sum. These statements use the repository's actual Rough,
not a residue-density substitute. Both files replay locally with standard axioms.

**Written consequence, not audited in Lean.** For fixed h, the following
comparisons concern actual endpoints, without any random model:
```
R(P+h) - R(P) = C₊(h) + O_h(1/log Y).
R(P-h) - R(P) = Σ_(2h<p≤Y, p prime) 1/(p-h) + C₋(h) + O_h(1/log Y).
```
On the right, the old offset 1 and the new offsets up through h+1
give a fixed difference once Y>h+1. Old offsets 2 through Y are absent.
On the left, the portion a≤2h is fixed for large Y; the rest of the
reflected wheel is exactly the prime sum above. The boundary
Y<a≤Y+h costs O_h(1/Y). In the common tail reweighting by the shift
costs O_h(1/Y) by the reciprocal-square sum. Any new or lost survivor
there is charged to a prime p>Y in one of the h nearby integers
P±j and has weight at most 1/Y. For a fixed j, the count of such primes
is at most log(P+h)/log Y by their distinct product. On the left the
case j=0 contributes nothing, since P has no prime divisors >Y.
Chebyshev's upper bound log P=O(Y) gives the stated error.
Replacing 1/(p-h) with 1/p changes the finite sum by a convergent
correction. Mertens for primes then gives an added log log Y on the
left, with a constant and o(1) remainder.

The positive shifts therefore share the unshifted primorial lane's
boundedness behavior; they are not independent candidate families.
Negative shifts cannot furnish a bounded subsequence. No conclusion
about R(P) itself, or the universal problem, follows.

Finite replay: exact rational checks on 36 signed-shift pairs.
