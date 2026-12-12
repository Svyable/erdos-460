#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
p=research/complement-sieve
lean_bin="${ERDOS460_LEAN_BIN:-$(command -v lean)}"
"$lean_bin" --version
[[ $("$lean_bin" --version) == *"version 4.36.0,"* ]]
python3 - <<'PY'
import json
from pathlib import Path
if Path("lean-toolchain").read_text().strip() != "leanprover/lean4:v4.36.0":
    raise RuntimeError("toolchain drift")
m=next(p for p in json.loads(Path("lake-manifest.json").read_text())["packages"] if p["name"]=="mathlib")
if m["rev"]!="fc4f59e577feb1a4956671bc04ac18aaaf8cd842":
    raise RuntimeError("mathlib drift")
PY
build="$(mktemp -d "${TMPDIR:-/tmp}/erdos460-sieve.XXXXXX")"
trap 'rm -rf "$build"' EXIT
audit="${ERDOS460_AUDIT_DIR:-$build}"
mkdir -p "$audit"
export LEAN_PATH="$build:${ERDOS460_MATHLIB_PATH:-$(lake env printenv LEAN_PATH)}"
"$lean_bin" -j1 -DwarningAsError=true -o "$build/AcquisitionFixedPoint.olean" research/AcquisitionFixedPoint.lean > "$audit/acquisition.log"
"$lean_bin" -j1 -DwarningAsError=true -o "$build/WeightedHall.olean" research/weighted-hall/WeightedHall.lean > "$audit/hall.log"
: > "$audit/audit.log"
for module in ComplementSieve GridCuts Controls; do
    "$lean_bin" -j1 -DwarningAsError=true -o "$build/$module.olean" "$p/$module.lean" | tee -a "$audit/audit.log"
done
python3 "$p/audit.py" "$audit/audit.log"
python3 "$p/replay.py"
python3 -O "$p/replay.py"
git rev-parse HEAD
git hash-object "$p/"*.lean
printf 'COMPLEMENT_SIEVE_EXIT=0\n'

