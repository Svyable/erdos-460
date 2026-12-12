#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
toolchain=leanprover/lean4:v4.36.0
lean +"$toolchain" --version
for module in AcquisitionFixedPoint CausalPeeling DistinctPrimeRank EarliestHistory ExactQuestions; do
    LEAN_PATH="$tmp" lean +"$toolchain" -DwarningAsError=true -o "$tmp/$module.olean" "research/$module.lean" | tee "$tmp/$module.log"
done
python3 - "$tmp/EarliestHistory.log" "$tmp/ExactQuestions.log" <<'PY'
import re,sys
from pathlib import Path
allowed={"propext","Classical.choice","Quot.sound"}
for path,expected in zip(sys.argv[1:],(12,30)):
    s=Path(path).read_text()
    rows=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",s)
    if len(rows)!=expected:
        raise SystemExit(f"{path}: expected {expected} reports, got {len(rows)}")
    for name,ax in rows:
        if set(x.strip() for x in ax.split(","))-allowed:
            raise SystemExit(f"{name}: unexpected axioms {ax}")
    print(f"{expected} standard-axiom audits passed")
PY
python3 research/check_earliest_history.py
python3 -O research/check_earliest_history.py
