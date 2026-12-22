#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH=.
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
for m in Depth460 Retry460 Quotient460 Trough460 Height460; do
  lean -DwarningAsError=true -o "$m.olean" "$m.lean" >"$work/$m.log"
done
cat "$work/Height460.log"
test "$(grep -Ec "depends on axioms: \[propext, (Classical.choice, )?Quot.sound\]$" "$work/Height460.log")" = 8
leanchecker -v Height460
cat > "$work/FalseCut.lean" <<'LEAN'
import Height460
open ErdosGen.Depth460
example : 27 ∉ scan true 182 27 := by decide
LEAN
if lean "$work/FalseCut.lean" >"$work/bad.log" 2>&1; then exit 1; fi
grep 'is false' "$work/bad.log"
python3 -O height_check.py
