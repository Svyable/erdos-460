#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
shifted_build=$(mktemp -d)
trap 'rm -rf "$shifted_build"' EXIT
if [[ -n "${SHIFTED_PROFILE_LEAN:-}" ]]; then
  shifted_lean=("$SHIFTED_PROFILE_LEAN")
  shifted_checker="$(dirname "$SHIFTED_PROFILE_LEAN")/leanchecker"
else
  shifted_lean=(lean +leanprover/lean4:v4.36.0)
  shifted_checker="$(dirname "$(elan which --toolchain leanprover/lean4:v4.36.0 lean)")/leanchecker"
fi
"${shifted_lean[@]}" --version | tee "$shifted_build/version.log"
grep -q 'version 4.36.0,' "$shifted_build/version.log"
git rev-parse HEAD
for name in AcquisitionFixedPoint SeedRetirement OwnerProfile ShiftedOwnerProfile; do
  src="research/$name.lean"
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|native_decide)([^[:alnum:]_]|$)|^[[:space:]]*(axiom|constant)[[:space:]]' "$src"; then
    exit 1
  fi
  git hash-object "$src"
  LEAN_PATH="$shifted_build" "${shifted_lean[@]}" -DwarningAsError=true -o "$shifted_build/$name.olean" "$src" | tee "$shifted_build/$name.log"
done
python3 - "$shifted_build" <<'PY'
import re, sys
from pathlib import Path
root = Path(sys.argv[1])
names = set("""shifted_balance reverse_shifted_balance shifted_determinant_ne shifted_envelope_bounds common_translated_modulus_lt translated_slot_gaps_dvd same_owner_translated_product_lt same_owner_translated_power_lt translated_two_label_control reversed_gap_control translated_lateness_boundary noncoprime_boundary mixed_translation_boundary""".split())
allowed = {"propext", "Classical.choice", "Quot.sound"}
pattern = re.compile(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)")
found = []
for module in ("AcquisitionFixedPoint", "SeedRetirement", "OwnerProfile", "ShiftedOwnerProfile"):
    content = (root / (module + ".log")).read_text()
    matches = list(pattern.finditer(content))
    if not matches:
        raise SystemExit(("missing axiom reports", module))
    for match in matches:
        name, raw = match.groups()
        axioms = {s.strip() for s in (raw or "").split(",") if s.strip()}
        if not axioms <= allowed:
            raise SystemExit(("nonstandard axioms", name, axioms))
        if name.startswith("Erdos460.ShiftedOwnerProfile."):
            found.append(name.rsplit(".", 1)[1])
if len(found) != len(names) or set(found) != names:
    raise SystemExit(("wrong named audit set", found, names-set(found)))
print("13 named shifted-profile audits PASS; imported reports standard only")
PY
PATH="$(dirname "$shifted_checker"):$PATH" LEAN_PATH="$shifted_build" "$shifted_checker" -v ShiftedOwnerProfile
python3 research/check_shifted_owner_profile.py
python3 -O research/check_shifted_owner_profile.py
echo "SHIFTED_OWNER_PROFILE_EXIT=0"
