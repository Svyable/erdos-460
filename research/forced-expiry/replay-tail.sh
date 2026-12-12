#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
lean -DwarningAsError=true -o "$tmp/Expiry.olean" Expiry.lean > "$tmp/base.log"
diff -u replay.log "$tmp/base.log"
LEAN_PATH="$tmp" lean -DwarningAsError=true -o "$tmp/TailTransport.olean" TailTransport.lean > "$tmp/tail.log"
diff -u tail.log "$tmp/tail.log"
python3 - "$tmp/base.log" "$tmp/tail.log" <<'PY'
import re,sys
from pathlib import Path
for f,N in zip(sys.argv[1:],[23,16]):
    lines=Path(f).read_text().splitlines()
    if len(lines)!=N:
        raise SystemExit(f"expected {N} audits, got {len(lines)}")
    for line in lines:
        if line.endswith("does not depend on any axioms"): continue
        m=re.fullmatch(r"'[^']+' depends on axioms: \[([^\]]*)\]",line)
        if not m or not set(m[1].split(", ")) <= {"propext","Classical.choice","Quot.sound"}:
            raise SystemExit(line)
print("PASS: 39 audited declarations, standard axioms only")
PY
if grep -nE 'sorryAx|\b(sorry|admit)\b' Expiry.lean TailTransport.lean; then exit 1; fi
python3 check_tail.py > "$tmp/tests.log"
diff -u tail-tests.log "$tmp/tests.log"
python3 -O check_tail.py > "$tmp/tests-opt.log"
diff -u tail-tests.log "$tmp/tests-opt.log"
cat "$tmp/tests.log"
