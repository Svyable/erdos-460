#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
D=$(mktemp -d)
trap 'rm -rf "$D"' EXIT
lean --version
lean -DwarningAsError=true -o "$D/Delay.olean" research/middle-delay/Delay.lean >"$D/base.log"
LEAN_PATH="$D" lean -DwarningAsError=true -o "$D/RootFibre.olean" research/root-fibre/RootFibre.lean >>"$D/base.log"
lean -DwarningAsError=true -o "$D/AcquisitionFixedPoint.olean" research/AcquisitionFixedPoint.lean >>"$D/base.log"
LEAN_PATH="$D" lean -DwarningAsError=true -o "$D/GlobalCodegree.olean" research/global-codegree/GlobalCodegree.lean | tee "$D/axioms.txt"
test "$(grep -c 'depends on axioms:' "$D/axioms.txt")" = 17
if grep -vE "^'[^']+' depends on axioms: \\[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\\]$" "$D/axioms.txt"; then exit 1; fi
if grep -nE '(^|[^[:alnum:]_])(sorry|admit|axiom|native_decide)([^[:alnum:]_]|$)' research/global-codegree/GlobalCodegree.lean; then exit 1; fi
(cd "$D"; LEAN_PATH="$D" leanchecker GlobalCodegree)
python3 research/global-codegree/replay.py | tee "$D/normal.txt"
python3 -O research/global-codegree/replay.py | tee "$D/optimized.txt"
cmp "$D/normal.txt" "$D/optimized.txt"
echo PASS
