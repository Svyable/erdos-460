#!/usr/bin/env bash
# Lean 4.36 only. No Lake project or Mathlib required.
set -euo pipefail
cd "$(dirname "$0")"
lean --version | grep 'version 4.36.0,'
if [ -n "${REPLAY_BUILD:-}" ]; then
    out="$REPLAY_BUILD"
else
    out=$(mktemp -d)
    trap 'rm -rf "$out"' EXIT
fi
export LEAN_PATH="$out"
for module in OddProof RoughCore PrimeObstruction ActualScan WeightedCore Dyadic Smooth PrimeDivergence CompositeMass SparseCentre; do
    echo "Checking $module"
    lean -j1 -DElab.async=false -DwarningAsError=true -o "$out/$module.olean" "$module.lean" | tee "$out/$module.log"
    leanchecker -v "$module"
done
python3 - "$out" <<'PY'
import re,sys,pathlib
out = pathlib.Path(sys.argv[1])
found = {}
for f in out.glob("*.log"):
    for name,axes in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", f.read_text()):
        allowed = {'propext','Classical.choice','Quot.sound'}
        if set(map(str.strip, axes.split(','))) - allowed:
            raise SystemExit(f"Unexpected dependency for {name}: {axes}")
        found[name.rsplit('.',1)[-1]] = axes
expected = {'selected_proper_iff','selected_rough_iff','classification','composite','realize','prime_block','simultaneous','actual','rough_bound','prime_lower','weighted','tail','many','family_divergence','choose_centre','separation','forced_owner'}
if set(found) != expected: raise SystemExit(f"Audit mismatch {set(found)}")
print("PASS. Seventeen named axiom audits and ten module replays.")
PY
