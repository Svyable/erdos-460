# Erdős 460: elementary proper-only oscillation

See [complete written argument and prior art](research/ElementaryProper.md). The Mathlib-only Lean source is a candidate for the limsup direction; the stronger elementary mean argument is not yet formalized. No Palomar registration or novelty claim. The previously audited 4.32 negative result is retained in PR #1.

## Further mathematical result

[Proper-only limiting law](research/ProperLimitingLaw.md): elementary written proof of weak convergence, convergence of means, positive-density high values and an exponential upper tail of the limiting distribution in both greedy conventions. The new uniform asymptotic L1 tail estimate holds even for arbitrary admissible families. This result is not yet formalized or independently reviewed.

## Zero-liminf frontier

[Residue suppression and conditional progression means](research/ZeroLiminf.md): written proof candidate of liminf zero in both conventions, with quantitative bound O((1+log log y)/log y) and positive lower density of arbitrarily small values. Two finite suppression lemmas have Lean candidates; full analytic formalization and independent review pending. No novelty or Palomar registration claimed.

[Elementary zero-liminf proof](research/ElementaryZeroLiminf.md): removes the uniform sieve and Mertens inputs by conditioning the limiting law and using smaller periodic prime products. Written proof only. The finite offset periodicity and high-value arithmetic progression now have Lean candidates; exact-head CI/audit required.

## No atom at zero

[Finite random-sieve second-moment reduction](research/NoAtomAtZero.md): written proof candidate of zero mass at zero and a direct finite-density small-value bound, using only finite CRT, elementary prime products, and a pair-correlation estimate. Deterministic witness and reservation lemmas have Lean candidates; second moment and density formalization remain outstanding. No novelty or registration claim.

## Exact-zero classification

[Deterministic prime-interval reduction](research/ExactZero.md): eventual strict positivity and exact finite zero lists using Nagura's classical interval theorem plus a small reproducible computation; the interval implication and abstract finite second-moment inequality are Mathlib-only Lean candidates. The full classification is not yet formalized.

## Prime reservation and full-sum obstruction

[Exact reservation reduction and local obstruction](research/PrimeReservationAndLocalObstruction.md): proper emptiness iff all primes below n are reserved; sharp minimum finite-prefix weights for the full question in both conventions; algebraic reduction of the second-moment pair count. Lean candidates, not yet exact-head verified.

## Independent sieve-counting library

`SieveCounts.lean` isolates exact one-offset and two-offset product-space cardinalities, the local pair-correlation factors, and a telescoping bound. Separate `Finite sieve count audit` CI checks it independently of the greedy proof. CRT transport, divisor expansion and global density remain unformalized; no verification claim before CI.
