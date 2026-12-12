#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
toolchain=leanprover/lean4:v4.36.0
if [[ -n "${OWNER_PROFILE_LEAN:-}" ]]; then
  profile_lean=("$OWNER_PROFILE_LEAN")
  profile_checker="$(dirname "$OWNER_PROFILE_LEAN")/leanchecker"
else
  profile_lean=(lean +"$toolchain")
  profile_checker="$(dirname "$(elan which lean)")/leanchecker"
fi
"${profile_lean[@]}" --version | tee "$tmp/version.log"
grep -q 'version 4.36.0,' "$tmp/version.log"
git rev-parse HEAD
for src in research/AcquisitionFixedPoint.lean research/SeedRetirement.lean research/OwnerProfile.lean; do
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|native_decide)([^[:alnum:]_]|$)|^[[:space:]]*(axiom|constant)[[:space:]]' "$src"; then
    exit 1
  fi
done
"${profile_lean[@]}" -DwarningAsError=true -o "$tmp/AcquisitionFixedPoint.olean" research/AcquisitionFixedPoint.lean | tee "$tmp/parent.log"
LEAN_PATH="$tmp" "${profile_lean[@]}" -DwarningAsError=true -o "$tmp/SeedRetirement.olean" research/SeedRetirement.lean | tee "$tmp/seed.log"
LEAN_PATH="$tmp" "${profile_lean[@]}" -DwarningAsError=true -o "$tmp/OwnerProfile.olean" research/OwnerProfile.lean | tee "$tmp/profile.log"
python3 - "$tmp/parent.log" "$tmp/seed.log" "$tmp/profile.log" <<'PY'
import re, sys
from pathlib import Path
names = set("""late_not_owner_dvd profile_balance profile_determinant_ne common_modulus_lt profile_gcd_lt prime_coprime_product prime_product_dvd same_slot_gap_dvd same_owner_profile_product_lt power_le_product same_owner_profile_power_lt block_envelope same_owner_block_power_lt late_target_boundary repeated_label_boundary""".split())
allowed = {"propext", "Classical.choice", "Quot.sound"}
pattern = re.compile(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)")
found = []
for path in sys.argv[1:]:
    text = Path(path).read_text()
    matches = list(pattern.finditer(text))
    if not matches:
        raise SystemExit(("no axiom reports",path))
    for match in matches:
        name, ax = match.groups()
        actual = {x.strip() for x in (ax or "").split(",") if x.strip()}
        if not actual <= allowed:
            raise SystemExit(("nonstandard axioms",name,actual))
        if name.startswith("Erdos460.OwnerProfile."):
            found.append(name.rsplit(".",1)[1])
if len(found) != len(names) or set(found) != names:
    raise SystemExit(("wrong named audits",found,names-set(found)))
print("15 exact named profile audits PASS; imported core reports standard only")
PY
PATH="$(dirname "$profile_checker"):$PATH" LEAN_PATH="$tmp" "$profile_checker" -v OwnerProfile
python3 research/check_owner_profile.py
python3 -O research/check_owner_profile.py
echo "OWNER_PROFILE_EXIT=0"
