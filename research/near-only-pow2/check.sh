#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp research/AcquisitionFixedPoint.lean research/quarter-rough-weight-wall/QuarterWeightWall.lean research/near-only-pow2/NearOnlyPowerTwo.lean "$tmp/"
test "$(git hash-object "$tmp/AcquisitionFixedPoint.lean")" = 8f72fe48981c6466fd41659726ad9fea33f56ea1
test "$(git hash-object "$tmp/QuarterWeightWall.lean")" = b9fe6a2a6b5fe52832a7c06574b19fcf90b20a93
lean_bin="$(lean --print-prefix)/bin/lean"
lake env bash -c '
  set -euo pipefail
  cd "$1"
  export LEAN_PATH="$PWD:${LEAN_PATH:-}"
  "$2" -DwarningAsError=true -o AcquisitionFixedPoint.olean AcquisitionFixedPoint.lean > parent.log
  "$2" -DwarningAsError=true -o QuarterWeightWall.olean QuarterWeightWall.lean > wall.log
  "$2" -DwarningAsError=true NearOnlyPowerTwo.lean | tee near.log
' _ "$tmp" "$lean_bin"
python3 - "$tmp/near.log" <<'PY'
import re,sys
from pathlib import Path
s=Path(sys.argv[1]).read_text()
rows=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",s,re.S)
names={"near_of_binary_height","pow2_oddWheel_exists","pow2_anchor_prime","prime_row_near_only","prime_tail_five_unbounded","near_only_lower","pow2_near_only_unbounded"}
if len(rows)!=len(names) or {n.rsplit(".",1)[-1] for n,_ in rows}!=names:
    raise SystemExit(s)
for n,ax in rows:
    if {a.strip() for a in ax.split(",") if a.strip()}-{"propext","Classical.choice","Quot.sound"}:
        raise SystemExit((n,ax))
if re.sub(r"'[^']+' depends on axioms: \[[^\]]*\]","",s,flags=re.S).strip():
    raise SystemExit(s)
print("PASS 7 named standard-axiom audits")
PY
python3 research/near-only-pow2/check.py
python3 -O research/near-only-pow2/check.py
