# Erdős #460: sharp 30-wheel packing of quarter-rough owner hits

**Scope:** Exact finite local strengthening of the owner-wheel draft
[Svyable/erdos-460 PR #122](https://github.com/Svyable/erdos-460/pull/122)
at parent SHA `5b675c136e17baf956dd2b83e941c60b3bca85b7`.
No main-conjecture resolution, analytic distribution claim, or novelty/priority claim.

**Verification state (December 12, 2026):** The arithmetic replay passes in normal and optimized Python. Individual Lean bridge declarations have printed only standard axioms in a compilation where other declarations failed. A clean exit-0 build of the full 30-wheel module has NOT yet been obtained; the stacked PR remains a draft. The bridge was split into `OwnerWheelThirtyBridge.lean` and has a separate CI gate. The capacity statement below is a written, unconditional finite proof, not yet a clean-build Lean theorem. There is no resolution of the full Erdős #460.


## 1. New unconditional finite bridge

Fix n divisible by 30 and a positive greedy-selected anchored owner b.
Thus gcd(n,b)=1. For a rejection witness in the quarter-rough band
a=b+2p, a>=20, p prime and p|n-b, the existing `OwnerTarget n b p`
plus `owner_wheel` prove

- 2 does not divide p;
- 3 and 5 divide neither p nor a=b+2p.

Writing the five tests as `WheelMask b p`, the permissible p modulo 30
are exactly **three residue classes**, for every b coprime to 15.
The exact list for b=1 is 11,23,29 modulo 30. This is an elementary
finite wheel, no probabilistic assumption.

For any finset A of targets of owner b in [L,U], with a>=20, Lean proves

    A.card <= 3 * (floor((U-L)/60) + 1).

Map each target a=b+2p injectively to the pair
`(floor((a-L)/60), p mod 30)`.
The second coordinate has three choices, and the first has
`floor((U-L)/60)+1` choices. This removes two of the five
60-slot positions left by the earlier 12-spacing bound.

The theorem is uniform over n,L,U,owner b and the target set A.
It is **not** a bound on the union of the targets of all owners and
does not imply accepted reciprocal mass diverges.

## 2. Exact sharpness for a genuine anchored greedy history

Let n=51360 and b=1. Then

    n-1 = 7*11*23*29.

The owner 1 is always selected. The offsets

    a=23 (p=11),  a=47 (p=23),  a=59 (p=29)

satisfy `a=1+2p`, `p|n-1`, `p|n-a` and the quarter-rough
condition `a<4q` for every prime q dividing n-a.
They all lie in [1,60]. In fact all three are rejected in the
*actual* anchored greedy history, not a relaxed assignment.

Consequently a proposed two-per-60 theorem is false even on
the real anchored greedy system; the universal upper coefficient
three is optimal for this class of finite local wheel arguments.

## 3. Verification and the wall

- `OwnerWheelThirty.lean` imports the pinned PR #122 proof rather
  than cloning its status. It contains the five-wheel transfer,
  finite residue count, exact finset injection, and two sharpness theorems.
- `replay_thirty.py` independently compares prime-ledger acceptance
  against direct prefix gcd. It checks 80 endpoints n divisible by 30,
  plus the explicit sharp witness at n=51360. It runs with `python3`
  and `python3 -O`.
- `.github/workflows/owner-wheel-thirty.yml` uses Lean 4.33.1,
  Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`,
  warning-as-error and `#print axioms` against standard axioms.

**Missing implication:** To resolve #460, one must convert a
*same-endpoint, across-owner* budget of these wheel-restricted hits
into a growing accepted reciprocal lower bound, or construct
actual endpoints with bounded complete sums. The three-per-60
local count has a residual additive three per owner and cannot
silently be summed over owners.
