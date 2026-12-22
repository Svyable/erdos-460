#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
D=$(mktemp -d)
trap 'rm -rf "$D"' EXIT
lean --version
lean -DwarningAsError=true -o "$D/Delay.olean" research/middle-delay/Delay.lean >"$D/base.log"
LEAN_PATH="$D" lean -DwarningAsError=true -o "$D/RootFibre.olean" research/root-fibre/RootFibre.lean >>"$D/base.log"
LEAN_PATH="$D" lean -DwarningAsError=true -o "$D/GrowingMask.olean" research/growing-mask/GrowingMask.lean | tee "$D/axioms.txt"
test "$(grep -c 'depends on axioms:' "$D/axioms.txt")" = 9
if grep -vE "^'[^']+' depends on axioms: \\[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\\]$" "$D/axioms.txt"; then exit 1; fi
if grep -nE '(^|[^[:alnum:]_])(sorry|admit|axiom|native_decide)([^[:alnum:]_]|$)' research/growing-mask/GrowingMask.lean; then exit 1; fi
(cd "$D"; LEAN_PATH="$D" leanchecker GrowingMask)
python3 research/growing-mask/replay.py | tee "$D/normal.txt"
python3 -O research/growing-mask/replay.py | tee "$D/optimized.txt"
cmp "$D/normal.txt" "$D/optimized.txt"
echo PASS
