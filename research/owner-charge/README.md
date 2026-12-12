# Owner charge conversion and constant-one falsifier for Erdős #460

Stacked on #122 (`5b675c1`). Labels: Lean finite theorems and one
explicit falsifier family; no divergence, no bounded subsequence, no
Palomar or upstream claim. Primorial-only evidence is not used for
the negative statement.

## What is proved (Lean, general `n`, both anchors)

- `quarter_forced_of_no_eligible_predecessor`: a quarter-rough
  candidate `8 ≤ a < n` with no eligible odd-gap predecessor
  `a - 2p` active and no reserve obstruction is selected, in either
  anchor convention at the same `n`. This is the pointwise-supply
  direction of the exact rejection classification.
- `owner_witness_prod_dvd` / `owner_witness_prod_le`: distinct
  witness primes billed to one owner `b` have product dividing
  `n - b`, hence at most `n - b`. No primorial, parity, or anchor
  hypothesis.
- `owner_charge_le_card_div`: the reciprocal charge of one owner's
  fibre above `L` is at most `card / L`.
- `owner_pow_card_le`: `L ^ card ≤ 4 ^ card * (n - b)`, the product
  constraint in exponential form.
- `owner_interval_charge_le_twelve`: under `3 ∣ n`, `3 ∤ b`, the
  twelve-slot spacing cap of #122 gives fibre charge in `[L, U]` at
  most `((U - L) / 12 + 1) / L`.

## Exact wall: constant-one per-owner charge is false

`owner_charge_one_fails_unbounded`: for every `s`, at
`n = 107534 + 645795150 * s`, in **both** anchor conventions, owner
`9` is selected and rejects the quarter-rough rows `19, 31, 43, 55`
via witness primes `5, 11, 17, 23` (product `21505 ∣ n - 9`), all
below the cubic cutoff `a³ < 64n`, yet

    1/19 + 1/31 + 1/43 + 1/55 = 1583748/1392985 · (1/9) > 1/9.

So the cubic-band charge "rejected weight ≤ owner weight `1/b`"
does not extend below the cubic cutoff with constant one, even with
distinct witnesses, the product constraint, and twelve-slot spacing
(the rows are exactly 12 apart). Any aggregate conversion needs a
constant at least `1583748/1392985 ≈ 1.13695`, cross-owner
accounting, or a pointwise supply of candidates with no eligible
predecessor. Whether some absolute constant works for every owner
fibre is the next lemma; this family does not decide it, and it is
not a bounded subsequence for the full sum (complete `0 < a < n`
behaviour is untouched).

## Controls (`replay.py`, also under `python3 -O`)

- Native: exact 19-primorial prefix; owner 31 rejects 89 and 149
  (witnesses 29, 59; product divides `n - 31`; ratio
  `7378/13261 ≈ 0.556 < 1`).
- Foreign complete: every `12 ≤ n ≤ 2000`, both anchors, complete
  `0 < a < n` — 512,876 quarter candidates, 14,814 rejected; every
  owner fibre satisfies distinct witnesses, product dividing `n-b`,
  `card/L` charge, the power bound, and twelve-slot spacing where
  applicable. Max owner ratio there is `24651/25327 ≈ 0.97331` at
  `n = 944`, owner 9, rows 19/31/43 — the falsifier needs the fourth
  row and larger `n`. Ledger vs direct-gcd agreement checked
  complete at `n ∈ {97, 210, 944, 1157, 2000}`.
- Falsifier family checked at `s = 0, 1, 2` by direct gcd tests in
  both conventions, with the exact small-prime quarter test.
- Boundary: `a = 10, p = 3` is quarter-rough but below the
  twelve-slot threshold; `4p > a` is strict at `a = 19, p = 5`.

## Replay

Lean 4.33.1 / Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`
(workflow `owner-charge.yml`): copy `HalfRough.lean`,
`QuarterRough.lean`, `OwnerWheel.lean`, `OwnerCharge.lean` into a
fresh directory, build the first three to oleans with
`lean -DwarningAsError=true`, then check `OwnerCharge.lean` the same
way and audit the eight printed axiom rows (standard axioms only).

Next lemma: decide whether an absolute constant `C` bounds every
owner fibre ratio `b · Σ 1/(b + 2p)` under the full greedy
hypotheses, or construct fibres with ratio exceeding any given `C`;
equivalently, find the pointwise supply that bypasses owner charge.
