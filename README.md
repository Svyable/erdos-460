# Erdős 460 — strict actual proper mean submission snapshot

**Submission only. Do not merge into any research or main branch.**

This isolated tree preserves the entire exact local dependency graph of
`FCReference.Erdos460.actualProperMean_wheel10_strict` from
[Svyable/erdos-460 @ 7112c0c5](https://github.com/Svyable/erdos-460/tree/7112c0c5f31ebe1ac15c436127f47d49aa944cb3).
All 25 local proof-source modules are byte-identical; their Git blob hashes and
the pinned project manifest/toolchain are in `SOURCE-PIN.tsv`.
The two new wrappers compare one theorem plus the exact FC definitions.
The clean tree consists of the original project directory, both wrappers,
license/notice files, this provenance note, and the dedicated CI.
The parent commit retains the full research tree; no source branch,
registered entry, or older Palomar candidate has been changed.

This pruning is necessary because the full research tree contains legacy
Lean files outside this proof's dependency graph that do not use the module
system. All 27 copied Lean source files use modules and the largest has
2,380 lines. The Challenge imports only Mathlib and includes the exact
credited definitions of the literal FC greedy scan.

## Result and submission fields

- Project directory: `research/1081-depth-tariff`.
- Comparator: `research/1081-depth-tariff/comparator-proper-mean-wheel10.json`.
- Metadata: `research/1081-depth-tariff/formalization.yaml`.
- Endpoint: `FCProperMeanWheel10Certificate.actual_average_wheel10_strict`.

The actual proper-only Cesàro limit exists in both conventions; the
anchored limit is < 477/500 and the unanchored limit is < 1269/1000.
These are upper bounds rather than evaluations of the limits; no
claim about rough/full pointwise divergence. Earlier zero-liminf and
proper-only bounded-subsequence results are not claimed afresh.
See the source proof receipt [51731096174](https://github.com/Svyable/erdos-460/actions/runs/51731096174).
Novelty remains provisional; this snapshot is not a registration.

The official Comparator workflow builds the pinned source, checks the
literal definition comparisons, audits standard axioms, executes
independent kernels, and scans every Lean source in the submission tree.
