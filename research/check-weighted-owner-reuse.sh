#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
toolchain=leanprover/lean4:v4.36.0
lean +"$toolchain" --version
git rev-parse HEAD
for src in AcquisitionFixedPoint SeedRetirement WeightedOwnerReuse; do
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|native_decide)([^[:alnum:]_]|$)|^[[:space:]]*(axiom|constant)[[:space:]]' "research/$src.lean"; then exit 1; fi
  LEAN_PATH="$tmp" lean +"$toolchain" -DwarningAsError=true -o "$tmp/$src.olean" "research/$src.lean" | tee "$tmp/$src.log"
done
python3 - "$tmp" <<'PY'
import re,sys
from pathlib import Path
allowed={"propext","Classical.choice","Quot.sound"}
names=set("actual_owner_gap actual_owner_hit_card actual_owner_weighted_capacity far_label_budget aggregate_budget cut_load_budget cut_obstruction marginal_cut shared_owner_control".split())
for path in Path(sys.argv[1]).glob("*.log"):
    rows=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",path.read_text(),re.M)
    if not rows: raise SystemExit("no audits "+str(path))
    for name,axs in rows:
        if not {s.strip() for s in axs.split(",") if s.strip()}<=allowed:
            raise SystemExit((name,axs))
    if path.stem=="WeightedOwnerReuse" and {name.rsplit(".",1)[1] for name,_ in rows}!=names:
        raise SystemExit("missing audit names")
print("Weighted owner reuse: nine named audits")
PY
python3 research/check_weighted_owner_reuse.py
python3 -O research/check_weighted_owner_reuse.py
