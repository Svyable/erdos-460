# Certify rational rough mass at actual endpoints

`smallPacket_sound` certifies that a supplied list is distinct, has only actual legal rough offsets, and exceeds the strict rational threshold in the canonical list model. Its leaf checker keeps only the factorial residue modulo the positive remainder. A common upper cutoff can prove all rows rough; a failure at a common lower cutoff only proves at least one row is bad. The n=10 controls demonstrate both asymmetric failures. The required next steps are the adapter to the repository's Finset rough sum and a family of certificates valid for every sufficiently large endpoint. This is not rough divergence.

Pin: Lean 4.36.0, using only core modules. From this directory: `lean -DwarningAsError=true -o EndpointPacket.olean EndpointPacket.lean && LEAN_PATH=. leanchecker EndpointPacket`. Both passed before pushing. Fifteen declarations audited, all standard axioms or fewer. No full-repository CI claim.
