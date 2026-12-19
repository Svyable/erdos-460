# Erdős 460(iii): inverse sieve for a wheel with fixed odd holes

This excludes an endpoint family from a bounded-subsequence strategy. It does
not prove pointwise divergence or an endpoint bound for a growing set of holes.

Let E be a fixed finite set of odd primes and Q their product. Let Y grow and
consider centres M>Y+1 with every prime q≤Y outside E dividing M. Fix h≥1
and use the actual endpoint n=M−h. For a prime h<a≤Y, offset d=a−h has
translated integer n−d=M−a. A prime q≤d dividing M−a is either in E, or
divides M and hence a, which is impossible since q<a. Thus the exceptional
congruences q in E are the only obstructions; a hole above d is inactive.

At each q in E, one of 1 or 2 avoids M mod q, and both are reduced. CRT gives
a reduced class r modulo Q simultaneously avoiding every hole. Every prime
h<a≤Y in that class contributes 1/(a−h)≥1/a to the actual rough sum.
Dirichlet's reciprocal-prime theorem in reduced progressions implies that
the sum of 1/a in each such class, with a>h, diverges. There are only
finitely many reduced classes of the fixed modulus Q. Taking the largest
of their finite witness cutoffs proves uniform divergence in M. This final
analytic input is stated but not formalized here.

A stronger written consequence uses Mertens in arithmetic progressions:
if h≤exp((log Y)^δ), for fixed 0<δ<1, the same argument gives a lower
bound (1−δ) log log Y / φ(Q) − O_Q(1). This uses the prime range
max(3,h)<a≤Y and the difference of the AP harmonic estimates at the two
ends. The constant can be uniform in the finitely many reduced classes.
The bound applies to growing shifts, but still only fixed odd holes.

The restriction to odd holes is real: if 2 is omitted and M is odd then
every odd prime a with a−h≥2 is blocked by 2. More generally, for M odd, any
rough survivor with a≤2Y, a≥2h, a−h≥2 and a+1<M is even and smooth over the
fixed prime set E∪{2}. Indeed any odd divisor q outside E of an even a has
q≤a/2≤min(Y,a−h), and hence q divides M and blocks the offset. The written
reciprocal cost of this slice is at most 2∏_{q∈E∪{2}} (1−1/q)⁻¹, since
1/(a−h)≤2/a and the reciprocals of those smooth integers factor into
geometric series. For fixed h the omitted early offsets have bounded
harmonic mass too. The exclusion of a+1=M leaves at most the translated
unit contribution. This does not bound the mass beyond the wheel.
It generalizes the prefix obstruction in #292; it does not rescue that
odd-centre family. Also h=0 lacks the strict cutoff: a itself can block its
reflection.

PuncturedWheelReflection.lean verifies exact prime reflection, injection
into the harmonic offset sum, CRT selection, the finite-class uniform
reduction, and the parity failure. The rough condition is copied literally
from Finite.lean for standalone replay; the target is its actual weighted
finite rough offset sum. The usual change of coordinates is m=n−d. The
analytical AP estimates and a cross-module adapter to ProblemSpec are
not Lean-checked here. No priority claim.

Source for reciprocal divergence: Dirichlet's original 1837 memoir
[English translation](https://sites.math.rutgers.edu/~sg1108/Dirichlet.pdf).
The work builds on the repository's unpunctured RoughWheelReflection.lean.
