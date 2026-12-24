# Uniform eventual proper reciprocal mean ≤ 1.9

The new theorem is a bound on every admissible translated family, uniformly over all sufficiently large prefixes and not merely on the greedy choices. The population bound at threshold four is 21/40. See the independent Challenge.lean for the exact three statements.

Source: [draft #347](https://github.com/Svyable/erdos-460/pull/347) and exact certified head 9704788dc083e48a3a43526cc237a4c5ea663cc0 ([CI](https://github.com/Svyable/erdos-460/actions/runs/51623980571)). The 24 source blobs are unchanged. Solution.lean is a thin statement adapter. The challenge alone intentionally has sorry placeholders.

The mean cap is eventual, not a claim of sharpness or an equality for the greedy mean. This is not a new liminf claim and does not solve (i) or (iii). See formalization.yaml and THIRD_PARTY.md for attribution and scope. The registered 42/84 package is untouched. This isolated export is never to be merged into main. Official mechanical preflight is predictive only, not a registry registration.
