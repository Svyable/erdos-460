#!/usr/bin/env bash
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
test "$(cat lean-toolchain)" = 'leanprover/lean4:v4.36.0'
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
if grep -En '(^|[^A-Za-z0-9_])(sorry|admit|axiom)([^A-Za-z0-9_]|$)' research/support-rank/SupportRank.lean; then
  echo 'Unexpected proof escape'; exit 1
fi
lean -DwarningAsError=true -o "$tmp/AcquisitionFixedPoint.olean" research/AcquisitionFixedPoint.lean > "$tmp/parent.log"
LEAN_PATH="$tmp" lean -DwarningAsError=true research/support-rank/SupportRank.lean | tee "$tmp/axioms.log"
python3 - "$tmp/axioms.log" <<'PY'
import re, sys
from pathlib import Path
s = Path(sys.argv[1]).read_text()
rows = re.findall(r"depends on axioms: \[([^\]]*)\]", s)
count = len(rows) + s.count("does not depend on any axioms")
if count != 19:
    raise SystemExit(f"expected 19 audits, got {count}: {s}")
for row in rows:
    if not {x.strip() for x in row.split(",") if x.strip()} <= {"propext","Classical.choice","Quot.sound"}:
        raise SystemExit(f"unexpected axioms: {row}")
print("PASS 19 axiom reports")
PY
python3 research/support-rank/replay.py
python3 -O research/support-rank/replay.py
