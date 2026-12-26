# Harmonic depth tariff — extracting #1081's reusable mechanism

Source: haoruilee/jsp-000898-lean at 23eba0f60ecc2b3e7d2f5c380f048026dfab23f8,
JSP000898/HeckeDivergence.lean, Apache-2.0. The hereditary squarefree counting
lemma is retained verbatim apart from its namespace and visibility; no OAI,
Hecke, Tate or Siegel–Walfisz imports are needed for this slice. See the
original third-party notices in this directory and the donor's full [Apache-2.0 license](LICENSE), preserved byte-for-byte. The adapted source in this directory is Apache-2.0; the repository's root MIT license is unchanged. Mathlib exact donor pin.

For X>=4, let P be any allowed prime set, E exceptional primes, and H_P,H_E
the reciprocal sums of allowed and allowed-exceptional primes <=X.
For any M>=0 and 0<t<=1, the count of squarefree P-smooth n<=X with at most
M E-prime factors is bounded by

  sqrt(X) + 2 log(4) (X/log X) exp(H_P - (1-t) H_E) / t^M.

Tilt each E-prime by t in the reciprocal product. This is a finite
variable-depth extension of the donor's fixed-M polynomial bound.
For 0<M<=H_E the best t=M/H_E, giving exponential suppression
exp(-H_E + M - M log(M/H_E)) relative to the un-tilted tariff.
At M=0 use t->0 (or any explicit t>0). This exact optimizer calculation
is written, not a separate Lean endpoint yet.

Applications:
- #460: an average-over-endpoints auxiliary shallow-offset exclusion can
  combine this global count with the one-dimensional rough-offset sieve,
  but a fixed translated window is not hereditary. The quotient n/q
  leaves the offset window. No all-endpoint supply bound follows.
- #16: the hereditary counting tool may certify sparse multiplicative
  configurations; the directed prime-overlap proof remains the distinct
  #851 row-budget and fixed-modulus Mathlib PNT lane. Do not import 99
  analytic modules to use an elementary tariff.

The exact proof head `d4ff4ec6e102d8b911a8c366502401676ea58448`
[was certified](https://github.com/Svyable/erdos-460/actions/runs/51609837177):
seven named standard-only endpoints, warning-fatal direct source checking,
and independent kernel replay of `DepthTariff`. The all-integer extension
retains the distinct exceptional-prime depth without requiring squarefreeness. Mathematical priority
not asserted; the exponential tilt is a classical Chernoff mechanism.
