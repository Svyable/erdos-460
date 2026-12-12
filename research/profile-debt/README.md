# Selection-profile minimax debt certificates

Pinned parent #219: cad466573217e4a119bdaea7246cf718fb2dbaa4.
Strict anchored HalfRough.Greedy true, 0<a<n. This is finite unconditional
Lean progress, not a solution or a claimed historical first.

## New object

CompatibleFamily retains pairwise translated-mark coprimality and anchor
eligibility, but does NOT assume target selection. For every U subset T,
ProfileDebt has two types: t in T minus U, or a positive anchor-eligible
row strictly before ALL T whose mark conflicts with an accepted target in
U. ProfileSupport contains positive earlier offsets outside T, compatible
with U, anchor eligible, and actually sharing a factor with the debt.

For the actual U=T intersect B, every such debt has a genuine selected
payer in its support. A missed target has no payer in T because the
target family is pairwise coprime; a backward shadow precedes all T.
Thus accepted target weights and external payer weights are disjoint.

ProfileCertificate chooses any finite set Q of debts and nonnegative
rational w, such that at every possible positive owner outside T,
sum of w over supported debts is at most 1/c. This counts possible
overlap, not just the chosen witness. Finite sum interchange proves
accepted-target weight plus sum w <= actual selected prefix weight.
ProfileLowerCertificate requires a witness certificate for EVERY U
subset T, including the empty profile, with the same lower threshold L.
Taking the actual profile gives an unconditional lower bound. No LP
optimality, no arbitrary feasible assignment, no independence premise.
An empty support in a hypothetical branch certifies that the branch
cannot be actual, not that the full cost is infinite.

The localization is automatic: if all t in T satisfy t<=D, then every
debt is <=D (an unsafe shadow has at least one accepted target), and
every actual payer is strictly earlier. Hence profile_lower_bound_prefix
has the bound on the actual prefix, rather than only the full sum.

## Bridge to both bands

profile_plus_deep adds any same-endpoint strict deep inventory R with
D<a<n and all prime factors of n-a > F*a (F>=1) to the certified prefix
lower bound. These rows are forced and disjoint from the prefix.
deep_no_backward_shadow and deep_family_safe_before separately certify
a limitation: deep targets themselves cannot conflict with any earlier
row, so they supply baseline weight, not backward debt.

## Independent controls

The Python checker uses both literal gcd and factor-event scans, tests
every profile of small compatible families, checks exact fractional
capacity, actual debt coverage and localization, and checks disjoint
deep additivity. It does not solve an LP or claim optimality. At n=23,
T={18}, missing-target support is {3,8,13}; the accepted-target shadow
b=8 has support {2,5}. The two-branch certificate has minimum 1/13,
strictly improving the single-row support certificate 1/18 for that
inventory. This is a finite gain, not an asymptotic one. At n=11,
T={7,8}, the all-selected profile has an empty support at b=5:
one cannot use its certificate as an unconditional bound without
considering every profile.

## Verification and remaining gate

Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
13 named local audits, warningAsError exit 0, standard axioms only;
no new analytic input. Prior #219 supplies the exact definitions,
not inherited certification of this new proof. New workflow builds
all five parent files and ProfileDebt.lean, checks the named axiom
inventory, and runs both Python modes. Scoped module build, not root
Lake build.

For divergence it suffices to find, uniformly at each n, a target
inventory below D(n) and arithmetic certificates in every profile
whose common lower threshold plus the forced deep band tends to
infinity. This is a new exact sufficient formulation, not a proof of
that supply. No estimate on the optimizer, full divergence, bounded
full subsequence, merge, submission or mathematical priority claim.
