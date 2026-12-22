# Chronological pincer: delayed owners must reach much farther
     
Status: the factor-18 residual and uniform delayed-wheel theorems are
locally compiled in Lean 4.36 with standard axioms only. Exact-head CI
and independent replay receipts are separate. No resolution of Erdős #460(i) or (iii), priority
claim, registry submission, or transfer from a different endpoint.

## Same carrier
Fix an actual anchored greedy scan at n, s = n mod 2, and a source prime
p >= 5 with p not dividing n-s. A rejected offset a=s+p has an earlier
selected owner b of an odd prime q, and a=b+2jq with positive j. Each
q has a unique owner, including the possible anchor. Retain the same source
set and cutoff as SixReturns and ExceptionGrowth.

## Factor 18, same 39/40 contraction
Call a blocker near if j<=6 or a<=18b. For a fixed q not equal to 3 all
near returns have weight sum at most 39/(40q). If there is no long
return this is the existing six-return bound. Otherwise b>0 and all the
near returns satisfy j<=J=floor(17b/(2q)), J>=7.
Writing x=b/(2q)>=J/17, the normalized sum is at most

    sum(1/(x+j), 1<=j<=J, j not congruent r mod 3).

One residue r is impossible because p is prime >=5 and q !=3. For
7<=J<85, check the 234 exact rational cases at x=J/17. For J>=85,
pad to J'=3 ceil(J/3)<=J+2. A complete triple beginning at x+t
has mass at most
    1/(x+t+1)+1/(x+t+2)
      <= (2/3) log((x+t+3)/(x+t)).
Indeed the sum of the two reciprocals increases when their arguments are
spread symmetrically to x+t+3/4 and x+t+9/4. The lower bound
log(1+z)>=2z/(2+z), z>=0, then integrates each half-triple.
Telescoping gives <=(2/3) log(1+J'/x)<= (2/3) log(92/5)<=39/20,
using 1+17(1+2/J)<=92/5 for J>=85 and
log(92/5)=4 log 2+log(23/20)<=4 log 2+3/20<117/40.
Divide by 2q. For q=3 the unfiltered sum is <=log(18)/(2q)<1,
within the original additive allowance.

Hence the original ledger and height pincer imply growing full-plus-unpaid
mass even when *every* blocker of a surviving probe satisfies a>18b and
j>=7. Subtract the previous large-relative-label cap on those same rows;
nothing about the probe set or endpoint has changed.

The modular relaxation cannot simply use 19: normalized x=100/18,
J=100, omit residue 0, has sum >39/20. This is a falsifier of the
mod-3-only estimate, **not** a greedy counterexample.

## Arbitrarily strong chronology for severely delayed labels
For every integer T>=18 and real epsilon>0 there is B such that for every odd prime
q, every integer b>=Bq and s in {0,1},

    q * sum_{j>=1, b+2jq<=Tb, b+2jq-s prime}
                  1/(b+2jq) <= epsilon.                         (W)

This is uniformly independent of n and uses no prime distribution in APs.
Choose an odd squarefree wheel W=product_{3<=r<=Z, r prime} r such that
delta = (3/2) product_{3<=r<=Z} (1-1/r) <= epsilon/T. This is possible
by divergence of the prime reciprocal sum. For each r in W except q,
the linear coefficient 2q is invertible modulo r, so exactly one
residue of j mod r is forbidden. For q in W, ignoring it costs at most
3/2 in the density factor. For b>=Bq, taking B>=Z+2 ensures p>Z, so
no candidate prime can equal a wheel prime. Chinese remaindering leaves
at most delta W residue classes of j modulo W. In an initial interval
of J=floor((T-1)b/(2q)) positive j, the number surviving is at most
delta J + W. Each reciprocal is <=1/b. Therefore the left side
of (W) is <=delta (T-1)/2+Wq/b. Pick B>=2W/epsilon; this is <=epsilon.

For example, with epsilon=1/2 and B also >=12, every high-delay owner
b>=Bq pays its ENTIRE union of near-six and a<=Tb rows at cost <=1/(2q):
six returns are automatically within Tb. Other owners use the factor-18
bound and the same q=3 allowance. Thus for each fixed T>=18, the residual
mass grows with every blocker satisfying
    j>=7, a>18b, and (b<Bq or a>Tb).
The third clause really is a same-probe property, not a combination of
different lower bounds. The uniform wheel estimate (W) is Lean-checked;
the extended three-clause ledger is a written consequence, not an audited
Lean endpoint in this release. The wheel threshold B may depend heavily on T;
no growing T(n) is asserted without redoing the uniform height
specialization. The construction works for arbitrary large b/q before
any sieve asymptotic is applied.

## Remaining wall
Highly delayed labels can be forced arbitrarily far forward in relative
chronology, but moderately delayed/co-owned labels can still carry mass.
Neither chronology alone nor the large-relative-label cap establishes a
bounded total residual on bounded F. The target stays the original
FullDiverges true (or genuine joint bounded subsequence), not combined
divergence. For rough (iii), no owner charge substitutes for actual
roughness.

## Named endpoints and controls
- `ChronologyArithmetic.lean`: complete_slots, slots_bound, ratio19_fails.
- `LargeLabelDecay.lean`: large_probe_decay.
- `ChronologicalPincer.lean`: fiber18_bound, ledger18, far18_only,
  combined18_diverges, distant18_subset, residual18_growth, residual18_blockers.
- `WheelChronologyCore.lean`: wheel_residue_card, periodic_wheel_count,
  finite_wheel_charge.
- `WheelChronologyUniform.lean`: uniform_delayed_wheel.

The independent script checks 234 small seam cases, 33,981 actual greedy
fibers, and 1,554 wheel cases. Among the 241,886 old distant rejected probes
in the grid, 56,214 are now paid; 185,672 survive. These are finite controls,
not a claim about asymptotic proportions.
