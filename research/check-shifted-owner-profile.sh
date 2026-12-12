#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
if [[ -n "${SHIFTED_PROFILE_LEAN:-}" ]]; then
  profile_lean=("$SHIFTED_PROFILE_LEAN")
  profile_checker="$(dirname "$SHIFTED_PROFILE_LEAN")/leanchecker"
else
  profile_lean=(lean +leanprover/lean4:v4.36.0)
  profile_checker="$(dirname "$(elan which lean)")/leanchecker"
fi
"${profile_lean[@]}" --version | tee "$tmp/version.log"
grep -q 'version 4.36.0,' "$tmp/version.log"
git rev-parse HEAD
for name in AcquisitionFixedPoint SeedRetirement OwnerProfile ShiftedOwnerProfile; do
  src="research/$name.lean"
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|native_decide)([^[:alnum:]_]|$)|^[[:space:]]*(axiom|constant)[[:space:]]' "$src"; then exit 1; fi
  sha256sum "$src"
  LEAN_PATH="$tmp" "${profile_lean[@]}" -j1 -DwarningAsError=true -o "$tmp/$name.olean" "$src" | tee "$tmp/$name.log"
done
python3 - "$tmp" <<'PY'
import re, sys
from pathlib import Path
root = Path(sys.argv[1])
expected = set("""determinant_ne determinant_eq determinant_abs_lt common_dvd_determinant
shifted_common_modulus_lt slots_gap_dvd prime_product_int_dvd same_owner_displacement_product_lt
same_owner_displacement_power_lt displacement_abs_lt displacement_block_envelope
same_owner_displacement_block_power_lt slot_displacement_index arbitrary_profile_product_dvd
same_owner_arbitrary_profile_product_lt same_owner_arbitrary_profile_power_lt
displacement_factor_control negative_displacement_control""".split())
old = set("""late_not_owner_dvd profile_balance profile_determinant_ne common_modulus_lt
profile_gcd_lt prime_coprime_product prime_product_dvd same_slot_gap_dvd
same_owner_profile_product_lt power_le_product same_owner_profile_power_lt block_envelope
same_owner_block_power_lt late_target_boundary repeated_label_boundary""".split())
allowed = {"propext", "Classical.choice", "Quot.sound"}
pattern = re.compile(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)")
seen, seen_old = [], []
for name in ("AcquisitionFixedPoint", "SeedRetirement", "OwnerProfile", "ShiftedOwnerProfile"):
    matches = list(pattern.finditer((root / (name + ".log")).read_text()))
    if not matches: raise SystemExit(("missing audits", name))
    for m in matches:
        declaration, axioms = m.groups()
        used = {a.strip() for a in (axioms or "").split(",") if a.strip()}
        if not used <= allowed: raise SystemExit(("nonstandard axiom", declaration, used))
        if declaration.startswith("Erdos460.ShiftedOwnerProfile."): seen.append(declaration.rsplit(".", 1)[1])
        if declaration.startswith("Erdos460.OwnerProfile."): seen_old.append(declaration.rsplit(".", 1)[1])
if len(seen) != len(expected) or set(seen) != expected: raise SystemExit(("wrong shifted audits", seen))
if len(seen_old) != len(old) or set(seen_old) != old: raise SystemExit(("wrong original audits", seen_old))
print("PASS 18 shifted and 15 original exact named audits; all imports standard only")
PY
PATH="$(dirname "$profile_checker"):$PATH" LEAN_PATH="$tmp" "$profile_checker" -v ShiftedOwnerProfile
python3 research/check_owner_profile.py
python3 -O research/check_owner_profile.py
python3 research/check_shifted_owner_profile.py
python3 -O research/check_shifted_owner_profile.py
echo "SHIFTED_OWNER_PROFILE_EXIT=0"
