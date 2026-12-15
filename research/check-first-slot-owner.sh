#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
first_tmp=$(mktemp -d)
trap 'rm -rf "$first_tmp"' EXIT
first_toolchain=leanprover/lean4:v4.36.0
lean +"$first_toolchain" --version
git rev-parse HEAD
for src in AcquisitionFixedPoint SeedRetirement OwnerProfile FirstSlotOwner; do
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|native_decide)([^[:alnum:]_]|$)|^[[:space:]]*(axiom|constant)[[:space:]]' "research/$src.lean"; then exit 1; fi
  LEAN_PATH="$first_tmp" lean +"$first_toolchain" -j1 -M1024 -DwarningAsError=true -o "$first_tmp/$src.olean" "research/$src.lean" | tee "$first_tmp/$src.log"
done
python3 - "$first_tmp" <<'PY'
import re,sys
from pathlib import Path
allowed={"propext","Classical.choice","Quot.sound"}
names=set("first_slot_balance first_slot_gap_dvd actual_first_slot_label_gap first_slot_owner_product_cap first_slot_owner_power_cap late_owner_coprime first_slot_owner_gcd first_slot_owner_divisor_iff first_slot_owner_edge_iff first_slot_positive_blocker actual_first_slot_control first_slot_nonvacuous strict_cap_falsifier duplicate_label_falsifier zero_remainder_falsifier late_coprime_falsifier".split())
for path in Path(sys.argv[1]).glob("*.log"):
    rows=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",path.read_text(),re.M)
    if not rows: raise SystemExit("no audits "+str(path))
    for name,axs in rows:
        if not {s.strip() for s in axs.split(",") if s.strip()}<=allowed:
            raise SystemExit((name,axs))
    if path.stem=="FirstSlotOwner" and ({name.rsplit(".",1)[1] for name,_ in rows}!=names or len(rows)!=len(names)):
        raise SystemExit("missing/duplicate first-slot named audits")
print("PASS: sixteen first-slot named audits, standard axioms only")
PY
python3 research/check_first_slot_owner.py
python3 -O research/check_first_slot_owner.py
