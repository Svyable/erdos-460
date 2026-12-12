#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
slot_build=$(mktemp -d)
trap 'rm -rf "$slot_build"' EXIT
slot_toolchain=leanprover/lean4:v4.36.0
export ELAN_TOOLCHAIN="$slot_toolchain"
if [[ -n "${SLOT_PROFILE_LEAN:-}" ]]; then
  slot_lean=("$SLOT_PROFILE_LEAN")
  slot_checker=("$(dirname "$SLOT_PROFILE_LEAN")/leanchecker")
  export PATH="$(dirname "$SLOT_PROFILE_LEAN"):$PATH"
else
  slot_lean=(lean +"$slot_toolchain")
  slot_checker=(elan run "$slot_toolchain" leanchecker)
fi
"${slot_lean[@]}" --version | tee "$slot_build/version.log"
grep -q 'version 4.36.0,' "$slot_build/version.log"
git rev-parse HEAD
for module in AcquisitionFixedPoint SeedRetirement OwnerProfile SlotDifferenceProfile; do
  source="research/$module.lean"
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|native_decide)([^[:alnum:]_]|$)|^[[:space:]]*(axiom|constant)[[:space:]]' "$source"; then
    exit 1
  fi
  LEAN_PATH="$slot_build" "${slot_lean[@]}" -DwarningAsError=true \
    -o "$slot_build/$module.olean" "$source" | tee "$slot_build/$module.log"
done
python3 - "$slot_build" <<'PY'
import re, sys
from pathlib import Path
names = set("""chronology_boundary bounded_balance_modulus_lt hit_lt_window chronological_modulus_lt same_owner_chronological_product_lt same_owner_chronological_power_lt shifted_balance shifted_determinant_ne common_shifted_modulus_lt slot_difference_dvd same_owner_difference_product_lt same_owner_difference_power_lt unequal_slot_control""".split())
allowed = {"propext", "Classical.choice", "Quot.sound"}
pattern = re.compile(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)")
found = []
for module in ("AcquisitionFixedPoint", "SeedRetirement", "OwnerProfile", "SlotDifferenceProfile"):
    text = (Path(sys.argv[1]) / (module + ".log")).read_text()
    matches = list(pattern.finditer(text))
    if not matches:
        raise SystemExit(("no axiom reports", module))
    for match in matches:
        name, ax = match.groups()
        actual = {x.strip() for x in (ax or "").split(",") if x.strip()}
        if not actual <= allowed:
            raise SystemExit(("nonstandard axioms", name, actual))
        if name.startswith("Erdos460.SlotDifferenceProfile."):
            found.append(name.rsplit(".", 1)[1])
if len(found) != len(names) or set(found) != names:
    raise SystemExit(("wrong exact named audits", found, names-set(found)))
print("PASS thirteen named signed-profile audits; all parent reports standard only")
PY
LEAN_PATH="$slot_build" "${slot_checker[@]}" -v SlotDifferenceProfile
python3 research/check_slot_difference.py
python3 -O research/check_slot_difference.py
echo "SLOT_DIFFERENCE_EXIT=0"
