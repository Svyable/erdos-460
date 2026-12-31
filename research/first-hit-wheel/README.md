# First-hit wheel bridge: proof and certification ledger

This research branch composes the exact source definitions of PR #119 and
PR #123. It does not prove full Erdős #460. The source proofs are recompiled
with the target bridge; their previous verification is not inherited.

## Pinned sources

- Main: f1f50e81bb4cd59aa74103974ea60395b4770859.
- CausalPeeling: PR #119, 4af1d0c449b3b1fdba99e8265d1b145470105b4d.
- ShiftTail and ShiftTailWeight: PR #123, fb7215c713c04903180c954f734d204551a26174.
- Lean 4.36.0; Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.

## Exact new bridge

Wheel(M,Y) says every prime at most Y divides M; assume Y<M.

For s>=2 and a prime p>s with s+p<=Y, offset s+p belongs to
CausalPeeling.lower (M+s) 1. Among every earlier offset, its only possible
noncoprime collision is s. The anchor excludes that center. The prime
translate fails the first-round test at both exceptional shifts s=0,1.

For 0<s<p<=Y, prime p, offset p-s belongs to lower (M-s) 1.
This follows from its roughness. Beyond the original signed-tail
transients, the first round already agrees with the classified prime tail.

FirstHitWeight gives an explicit rational/list-to-real/finite-set weight
identity and certifies the same bounded signed-shift families at
sqrt(n-1), the cutoff of #119's FirstHitDivergence. The file is a proof
candidate until the dedicated weight job passes at the exact head.

## Scope of the remaining problem

For every C, find one N such that every n>=N has first-round reciprocal
mass at d<=sqrt(n-1) at least C; or replace the first round with a
stronger same-endpoint certificate and prove uniform mass. This is still
open. Positive/negative bounded wheel shifts do not exhaust endpoints.
Zero/unit shifts after the wheel cutoff and general endpoints remain.

At prime endpoints all positive offsets pass the anchor and first-round
membership reduces to ordinary roughness. No all-n conclusion follows from
density-one estimates, a fixed factor-rank bound, or finite primorial data.
The delayed multi-label construction in #113 is compatible with the
first-round criterion: one nonfresh factor excludes the whole mark.

## Nearby later work and attribution

PR #104 already proves half-rough selected-set inclusion; no priority claim
is made for that cutoff. PR #126 formalizes a sharp anchored delayed-label
wall. PR #158 provides a stronger cofactor-deadline envelope, with a
separate unresolved all-input mass premise. PR #162 proves exact positive
wheel selected-prefix descent. Those results are not imported or assigned
this branch's certification status. This branch's contribution is the
first-round transport and the connected rational/square-root weight bridge.

## Verification

Run bash research/first-hit-wheel/check.sh core and
bash research/first-hit-wheel/check.sh weight. The dedicated workflow
checks out the actual PR head SHA, builds the complete used donor chain,
audits every requested declaration and reruns the core through leanchecker.
Normal and optimized Python use explicit checks and compare reports.
Finite tests are falsifiers and regression controls, never asymptotic evidence.

The core bridge was checked locally with Lean 4.36.0, warning-as-error:
twelve named new declarations, only propext/Classical.choice/Quot.sound.
A fresh source-only build also rechecked all 25 acquisition, 29 peeling,
15 shift-tail and 12 new core audits. Each new module passes separate
leanchecker replay; the multi-module invocation crashed, so the replay
script now invokes the checker once per module. Remote exact-head checks
and the weighted proof are tracked independently.
No full root Lake build, full-conjecture certificate, merge or external
submission is claimed.

## Additional core transport

The stronger after-center statement classifies L1(M+s,d), for s<d<=Y,
as exactly d=s+1 or d=s+p with prime p>s. It distinguishes first-round
membership from the broader actual-selection prefix already studied in #162.
HalfRoughFirstHit transports the known parity cutoff from #104: an even
anchor and eligible d with every prime factor p of n-d satisfying d<=2p
force first-round membership. The n=88,d=7 control lies one unit below
that threshold and strictly below sqrt(n). Both extensions passed a local Lean 4.36.0 warning-as-error replay, with
only the standard axioms. Remote exact-head CI remains separate.
