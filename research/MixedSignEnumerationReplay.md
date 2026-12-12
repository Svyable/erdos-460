# Erdős 460 mixed covariance — enumeration Lean replay, bottom half (REDUCTION)

Status: internal research, **REDUCTION**. Does NOT prove Erdős 460,
does NOT prove `R(n) → ∞`, not a Palomar submission (no
`formal-conjectures` 460 statement exists upstream). `M_D < 0` remains
a statement about the profinite model.

## What changed vs #41

#41's exact residual: "the enumeration/recurrence execution is
certified in C, not replayed inside Lean (kernel replay of 148k prime
sums is the remaining gap; rounding rules and assembly are
Lean-proved)."

`research/MixedSignEnumerationReplay.lean` kernel-replays the
**enumerated bottom** half of `mixed-sign-core-interval-cert.c`:

- `a_d, H(d), u_d = 2H(d)a_d/d`, odd-prefix tables for `d ≤ 255`, same
  recurrence, scale `S = 2^60`, outward rounding (floor `lo`, ceil
  `hi`, endpoint min/max products);
- enumeration of odd squarefree `s ≤ 200000`, largest prime factor
  `L ≤ 101`, same recursion order as C `rec`, `c_s` by scaled upper
  endpoint `ceil(cHi/(q-2))`;
- per item `bottom = u_T - (pref[T] - pref[L-1])/s`, `T` least odd
  `≥ L` coprime to `s`, clamped, times `c_s`, summed by upper
  endpoints.

`enumResult_eq` by `decide +kernel` (no `native_decide`, standard
axioms only): count `4564`, scaled upper endpoint
`64236373285945390`, i.e. enumerated bottom `≤ 0.05572`, matching C
`enumerated bottom hi 0.055716172375369` at the scaled-integer level.
Soundness lemmas `bottom_le_of_mem` / `term_le_of_mem` / `ceilDiv_ge`
connect checker arithmetic to rational bounds given table membership
(rounding soundness from `MixedSignIntervalCert.lean`, input).

Kernel replay cost: ~2 min locally; CI timeout set accordingly.

## Exact residual after this flip

- Enumerated **prime** half (`prime_deficit_sup_hi` over 148k primes,
  `hi 0.066385445697962`), grouped tails, `parity_C(99)`, small-`D`
  check: still C-certified only. Naive kernel replay of the prime
  half is the remaining gap; a chunked/reflected certificate or an
  analytic prime-deficit bound replacing the sup computation are the
  two routes.
- Table identification with true `a_d/H(d)/u_d` is by copied
  recurrence; full induction over the table fold not formalized.
- Expansion identity / block / deficit argument: written proof of
  `MixedSignCoreBound.md`. `E_C ≤ 0`, exact `M_∞`, rate, ML-460
  unchanged/open.

Bridge intersections: NT × PR × CA × OC (as #41) × 68V15 (kernel
replay dispensing with the C scaffold for the bottom enumeration).
Clone inherits the proof plan only; status does not transfer to
`R(n) → ∞`.
