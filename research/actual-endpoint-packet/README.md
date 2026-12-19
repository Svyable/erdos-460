# Certify rational rough mass at actual endpoints

`smallPacket_sound` certifies that a supplied list is distinct, has only actual legal rough offsets, and exceeds the strict rational threshold in the canonical list model. Its leaf checker keeps only the factorial residue modulo the positive remainder. A common upper cutoff can prove all rows rough; a failure at a common lower cutoff only proves at least one row is bad. The n=10 controls demonstrate both asymmetric failures. The required next steps are the adapter to the repository's Finset rough sum and a family of certificates valid for every sufficiently large endpoint. This is not rough divergence.

Pin: Lean 4.36.0, using only core modules. From this directory: `lean -DwarningAsError=true -o EndpointPacket.olean EndpointPacket.lean && LEAN_PATH=. leanchecker EndpointPacket`. Both passed before pushing. Fifteen declarations audited, all standard axioms or fewer. No full-repository CI claim.

## Canonical rough-sum adapter

`EndpointPacketFinite.lean` proves that the checker uses precisely the
offsets in `Erdos460.roughSet` and that their rational mass casts to
`ProblemSpec.forcedWeight`. The translation `d ↦ n - d` is its own inverse
on the legal interval. The proof keeps the terminal translate 1.

- `checkSmallPacket_lt_weight` turns a passing packet into a strict lower
  bound on the real rough sum.
- `exists_packet_iff` proves completeness using the canonical list of all
  legal offsets (not an efficiency claim).
- `roughDiverges_iff_eventual_packets` exposes the exact remaining quantifier:
  for every threshold, a packet must pass at **every** sufficiently large
  endpoint. Arbitrarily many isolated passing endpoints do not suffice.

Run `bash research/actual-endpoint-packet/check.sh` from the checkout root
for warning-fatal elaboration, independent
kernel replay, and the named standard-axiom audit.
