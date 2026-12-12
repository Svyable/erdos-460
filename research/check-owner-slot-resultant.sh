#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
slot_tmp=$(mktemp -d)
trap 'rm -rf "$slot_tmp"' EXIT
slot_toolchain=leanprover/lean4:v4.36.0
if [[ -n "${OWNER_SLOT_LEAN_BIN:-}" ]]; then
  slot_lean=("$OWNER_SLOT_LEAN_BIN")
  slot_checker="$(dirname "$OWNER_SLOT_LEAN_BIN")/leanchecker"
else
  slot_lean=(lean +"$slot_toolchain")
  slot_checker="$(dirname "$(elan which lean)")/leanchecker"
fi
"${slot_lean[@]}" --version | tee "$slot_tmp/version.log"
grep -q 'version 4.36.0,' "$slot_tmp/version.log"
git rev-parse HEAD
for slot_module in AcquisitionFixedPoint SeedRetirement OwnerProfile OwnerSlotResultant; do
  slot_source="research/$slot_module.lean"
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|native_decide)([^[:alnum:]_]|$)|^[[:space:]]*(axiom|constant)[[:space:]]' "$slot_source"; then
    exit 1
  fi
  LEAN_PATH="$slot_tmp" "${slot_lean[@]}" -DwarningAsError=true \
    -o "$slot_tmp/$slot_module.olean" "$slot_source" | tee "$slot_tmp/$slot_module.log"
done
LEAN_PATH="$slot_tmp" "${slot_lean[@]}" -DwarningAsError=true \
  research/OwnerSlotResultantAudit.lean | tee "$slot_tmp/audit.log"
python3 - "$slot_tmp" <<'PY'
import re, sys
from pathlib import Path
names = set("slot_determinant_ne slot_gap_pos slot_gap_lt balanced_gap_dvd common_blocker_gap_dvd slot_gap_add slot_factors_length slot_gap_mem slot_factor_pos slot_factor_lt member_dvd_prod prod_pos prod_le_pow prod_lt_pow slot_resultant_pos slot_resultant_lt blocker_dvd_slot_resultant common_blocker_product_dvd common_blocker_product_lt same_owner_slots_product_dvd same_owner_slots_product_lt same_owner_slots_power_lt".split())
allowed = {"propext", "Classical.choice", "Quot.sound"}
pattern = re.compile(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)")
root = Path(sys.argv[1])
for module in ["AcquisitionFixedPoint", "SeedRetirement", "OwnerProfile"]:
    matches = list(pattern.finditer((root / (module + ".log")).read_text()))
    if not matches:
        raise SystemExit(("no parent axiom reports", module))
    for match in matches:
        name, axioms = match.groups()
        actual = {x.strip() for x in (axioms or "").split(",") if x.strip()}
        if not actual <= allowed:
            raise SystemExit(("nonstandard parent axioms", name, actual))

def audit(text):
    reports = list(pattern.finditer(text))
    found = []
    for match in reports:
        name, axioms = match.groups()
        actual = {x.strip() for x in (axioms or "").split(",") if x.strip()}
        if not actual <= allowed or not name.startswith("Erdos460.OwnerSlotResultant."):
            raise ValueError(("invalid axiom report", name, actual))
        found.append(name.rsplit(".", 1)[1])
    if len(found) != len(names) or set(found) != names:
        raise ValueError(("wrong named reports", found, names - set(found)))
    return True

text = (root / "audit.log").read_text()
audit(text)
good = ["'Erdos460.OwnerSlotResultant." + n + "' does not depend on any axioms" for n in sorted(names)]
audit("\n".join(good))
bad = [
    "\n".join(good[:-1]),
    "\n".join(good + good[:1]),
    "\n".join(good).replace("does not depend on any axioms", "depends on axioms: [sorryAx]", 1),
    "\n".join(good).replace("Erdos460.OwnerSlotResultant.", "Wrong.Namespace.", 1),
]
for index, test in enumerate(bad):
    try:
        audit(test)
    except ValueError:
        continue
    raise SystemExit(("negative audit control accepted", index))
print(str(len(names)) + " exact named slot-resultant audits PASS; four negative controls rejected")
PY
PATH="$(dirname "$slot_checker"):$PATH" LEAN_PATH="$slot_tmp" \
  "$slot_checker" -v OwnerSlotResultant
python3 research/check_owner_slot_resultant.py
python3 -O research/check_owner_slot_resultant.py
echo "OWNER_SLOT_RESULTANT_EXIT=0"
