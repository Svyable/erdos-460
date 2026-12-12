#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
TOOLCHAIN="$(cat ../lean-toolchain)"
test "$TOOLCHAIN" = "leanprover/lean4:v4.36.0"
TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT
lean +"$TOOLCHAIN" -DwarningAsError=true -o "$TMP/AcquisitionFixedPoint.olean" AcquisitionFixedPoint.lean > "$TMP/parent.log"
LEAN_PATH="$TMP" lean +"$TOOLCHAIN" -DwarningAsError=true -o "$TMP/BinaryWheel.olean" BinaryWheel.lean > "$TMP/wheel.log"
LEAN_PATH="$TMP" lean +"$TOOLCHAIN" -DwarningAsError=true -o "$TMP/BinaryFibres.olean" BinaryFibres.lean | tee "$TMP/audit.log"
python3 - "$TMP/audit.log" <<'PY'
import re, sys
s=open(sys.argv[1]).read()
rows=re.findall(r"depends on axioms: \[([^\]]*)\]",s)
if len(rows)+s.count("does not depend on any axioms") != 35:
    raise SystemExit("Wrong axiom count: "+s)
for row in rows:
    if not {x.strip() for x in row.split(",")} <= {"propext","Classical.choice","Quot.sound"}:
        raise SystemExit("Forbidden axiom: "+row)
PY
if grep -nE '(^|[[:space:]])(sorry|admit|axiom)([[:space:]]|$)' BinaryFibres.lean; then
  echo 'Unexpected proof escape or axiom declaration'; exit 1
fi
python3 binary-fibres/replay.py
python3 -O binary-fibres/replay.py
printf 'BUILD_EXIT_0: BinaryFibres, 35 axiom audits, normal and optimized replay\n'
