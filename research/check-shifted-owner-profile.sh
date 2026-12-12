#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
profile_tmp=$(mktemp -d)
trap 'rm -rf "$profile_tmp"' EXIT
profile_toolchain=leanprover/lean4:v4.36.0
lean +"$profile_toolchain" --version
git rev-parse HEAD
for src in AcquisitionFixedPoint SeedRetirement OwnerProfile ShiftedOwnerProfile; do
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|native_decide)([^[:alnum:]_]|$)|^[[:space:]]*(axiom|constant)[[:space:]]' "research/$src.lean"; then exit 1; fi
  LEAN_PATH="$profile_tmp" lean +"$profile_toolchain" -DwarningAsError=true -o "$profile_tmp/$src.olean" "research/$src.lean" | tee "$profile_tmp/$src.log"
done
python3 - "$profile_tmp" <<'PY'
import re,sys
from pathlib import Path
allowed={"propext","Classical.choice","Quot.sound"}
names=set("shifted_balance_forward shifted_balance_reverse shifted_determinant_ne common_shifted_modulus_lt shifted_slot_gaps_dvd same_owner_shifted_product_lt same_owner_shifted_power_lt shifted_block_envelope same_owner_shifted_block_power_lt nonzero_shift_control mixed_shift_falsifier lateness_falsifier mixed_shift_block_falsifier".split())
for path in Path(sys.argv[1]).glob("*.log"):
    rows=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",path.read_text(),re.M)
    if not rows: raise SystemExit("no audits "+str(path))
    for name,axs in rows:
        if not {s.strip() for s in axs.split(",") if s.strip()}<=allowed:
            raise SystemExit((name,axs))
    if path.stem=="ShiftedOwnerProfile" and {name.rsplit(".",1)[1] for name,_ in rows}!=names:
        raise SystemExit("missing named shift audits")
print("PASS: thirteen named shifted-owner audits, standard axioms only")
PY
python3 research/check_shifted_owner_profile.py
python3 -O research/check_shifted_owner_profile.py
