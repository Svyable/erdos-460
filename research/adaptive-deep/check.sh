#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
cd "$ROOT"
D=$(mktemp -d)
trap 'rm -rf "$D"' EXIT
lean --version
lean -DwarningAsError=true -o "$D/Delay.olean" research/middle-delay/Delay.lean > "$D/base.log"
LEAN_PATH="$D" lean -DwarningAsError=true -o "$D/Profile.olean" research/adaptive-deep/Profile.lean | tee "$D/axioms.txt"
test "$(grep -c 'depends on axioms:' "$D/axioms.txt")" = 7
if grep -vE "^'[^']+' depends on axioms: \\[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\\]$" "$D/axioms.txt"; then exit 1; fi
if grep -nE '(^|[^[:alnum:]_])(sorry|admit|axiom|native_decide)([^[:alnum:]_]|$)' research/adaptive-deep/Profile.lean; then exit 1; fi
(cd "$D"; LEAN_PATH="$D" leanchecker Profile)
python3 research/adaptive-deep/replay.py | tee "$D/normal.txt"
python3 -O research/adaptive-deep/replay.py | tee "$D/optimized.txt"
cmp "$D/normal.txt" "$D/optimized.txt"
echo PASS
