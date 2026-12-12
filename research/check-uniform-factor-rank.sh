#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
toolchain=leanprover/lean4:v4.36.0
lean +"$toolchain" --version
lean +"$toolchain" -DwarningAsError=true -o "$tmp/AcquisitionFixedPoint.olean" research/AcquisitionFixedPoint.lean > "$tmp/parent.log"
LEAN_PATH="$tmp" lean +"$toolchain" -DwarningAsError=true -o "$tmp/RoughFactorRank.olean" research/RoughFactorRank.lean > "$tmp/rank.log"
LEAN_PATH="$tmp" lean +"$toolchain" -DwarningAsError=true research/UniformFactorRank.lean | tee "$tmp/uniform.log"
python3 - "$tmp/uniform.log" <<'PY'
import re,sys
from pathlib import Path
s=Path(sys.argv[1]).read_text()
a=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",s)
if len(a)!=12:
    raise SystemExit(f"expected 12 audits, got {len(a)}")
for name,ax in a:
    if set(x.strip() for x in ax.split(","))-{"propext","Classical.choice","Quot.sound"}:
        raise SystemExit(f"{name}: unexpected axiom {ax}")
print("12 standard-axiom audits passed")
PY
python3 -O research/check_uniform_factor_rank.py
