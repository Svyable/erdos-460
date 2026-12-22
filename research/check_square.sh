#!/usr/bin/env bash
set -euo pipefail
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
mkdir -p "$out/research"
export LEAN_PATH="$out"
lean -o "$out/research/AcquisitionFixedPoint.olean" research/AcquisitionFixedPoint.lean > "$out/base.log"
lean -DwarningAsError=true -o "$out/research/SquareEscape.olean" research/SquareEscape.lean | tee "$out/audit"
leanchecker -v research.SquareEscape
for t in escape product_survives desert realize separation; do
  grep -Fxq "'Erdos460.Acquisition.SquareEscape.$t' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/audit"
done
sed 's/(sq : q < p\*p) (K : Nat)/(K : Nat)/' research/SquareEscape.lean > "$out/Bad.lean"
if lean "$out/Bad.lean" > "$out/bad.log" 2>&1; then exit 1; fi
grep -F 'omega could not prove the goal' "$out/bad.log"
python3 research/check_triples.py
