#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
toolchain=leanprover/lean4:v4.36.0
lean +"$toolchain" --version
git rev-parse HEAD
for src in research/AcquisitionFixedPoint.lean research/SeedRetirement.lean research/OwnerCutEscape.lean; do
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|native_decide)([^[:alnum:]_]|$)|^[[:space:]]*(axiom|constant)[[:space:]]' "$src"; then
    exit 1
  fi
done
lean +"$toolchain" -DwarningAsError=true -o "$tmp/AcquisitionFixedPoint.olean" research/AcquisitionFixedPoint.lean > "$tmp/parent.log"
LEAN_PATH="$tmp" lean +"$toolchain" -DwarningAsError=true -o "$tmp/SeedRetirement.olean" research/SeedRetirement.lean > "$tmp/seed.log"
LEAN_PATH="$tmp" lean +"$toolchain" -DwarningAsError=true -o "$tmp/OwnerCutEscape.olean" research/OwnerCutEscape.lean | tee "$tmp/core.log"
python3 - "$tmp/core.log" "$tmp/parent.log" "$tmp/seed.log" <<'PY'
import re,sys
from pathlib import Path
names=set("cutMask_mono shadow_cut_escape prime_coprime_of_not_dvd rewind_labels_distinct cut_escape_family closed_cut_forces_stride".split())
allowed={"propext","Classical.choice","Quot.sound"}
for i,path in enumerate(sys.argv[1:]):
    log=Path(path).read_text()
    found=set()
    for name,ax in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",log):
        actual={s.strip() for s in ax.split(",") if s.strip()}
        if not actual<=allowed: raise SystemExit((name,actual))
        if name.startswith("Erdos460.OwnerCutEscape."):
            found.add(name.rsplit(".",1)[1])
    for name in re.findall(r"'([^']+)' does not depend on any axioms",log):
        if name.startswith("Erdos460.OwnerCutEscape."):
            found.add(name.rsplit(".",1)[1])
    if i==0 and found!=names: raise SystemExit(("missing/extra audits",names-found,found-names))
print("Six exact named cut-escape audits PASS; parent and seed axiom output audited")
PY
LEAN_PATH="$tmp" leanchecker +"$toolchain" -v OwnerCutEscape
python3 research/check_owner_cut_escape.py
python3 -O research/check_owner_cut_escape.py
echo "OWNER_CUT_ESCAPE_EXIT=0"
