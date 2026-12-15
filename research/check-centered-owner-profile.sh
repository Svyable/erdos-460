#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
centered_build=$(mktemp -d)
trap 'rm -rf "$centered_build"' EXIT
if [[ -n "${CENTERED_PROFILE_LEAN:-}" ]]; then
  centered_lean=("$CENTERED_PROFILE_LEAN")
  centered_checker="$(dirname "$CENTERED_PROFILE_LEAN")/leanchecker"
else
  centered_lean=(lean +leanprover/lean4:v4.36.0)
  centered_checker="$(dirname "$(elan which --toolchain leanprover/lean4:v4.36.0 lean)")/leanchecker"
fi
"${centered_lean[@]}" --version | tee "$centered_build/version.log"
grep -q 'version 4.36.0,' "$centered_build/version.log"
git rev-parse HEAD 'HEAD^{tree}'
git diff --quiet HEAD -- research/AcquisitionFixedPoint.lean research/SeedRetirement.lean research/OwnerProfile.lean research/ShiftedOwnerProfile.lean research/CenteredOwnerProfile.lean research/OwnerQuotientRows.lean
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
for name in AcquisitionFixedPoint SeedRetirement OwnerProfile ShiftedOwnerProfile CenteredOwnerProfile OwnerQuotientRows; do
  src="research/$name.lean"
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|native_decide)([^[:alnum:]_]|$)|^[[:space:]]*(axiom|constant)[[:space:]]' "$src"; then
    exit 1
  fi
  git hash-object "$src"
  LEAN_PATH="$centered_build" "${centered_lean[@]}" -j2 -DwarningAsError=true -o "$centered_build/$name.olean" "$src" | tee "$centered_build/$name.log"
done
python3 - "$centered_build" <<'PY'
import re, sys
from pathlib import Path
root = Path(sys.argv[1])
names = set("""determinant_ne_of_coprime determinant_eq_center determinant_abs_lt_centered centered_modulus_lt actual_profile_divisibility same_owner_centered_product_lt same_owner_centered_power_lt centered_strict_control coprime_boundary""".split())
shifted_names = set("""determinant_ne determinant_eq determinant_abs_lt common_dvd_determinant shifted_common_modulus_lt slots_gap_dvd prime_product_int_dvd same_owner_displacement_product_lt same_owner_displacement_power_lt displacement_abs_lt displacement_block_envelope same_owner_displacement_block_power_lt slot_displacement_index arbitrary_profile_product_dvd same_owner_arbitrary_profile_product_lt same_owner_arbitrary_profile_power_lt displacement_factor_control negative_displacement_control""".split())
original_names = set("""late_not_owner_dvd profile_balance profile_determinant_ne common_modulus_lt profile_gcd_lt prime_coprime_product prime_product_dvd same_slot_gap_dvd same_owner_profile_product_lt power_le_product same_owner_profile_power_lt block_envelope same_owner_block_power_lt late_target_boundary repeated_label_boundary""".split())
quotient_names = set("""row_parameters first_window_row_iff first_window_row_before_iff actual_owner_row_before_acquisition_iff actual_owner_first_window_row_iff owner_denominator_control self_hit_control zero_cofactor_control""".split())
allowed = {"propext", "Classical.choice", "Quot.sound"}
pattern = re.compile(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)")
found, shifted_found, original_found, quotient_found = [], [], [], []
for module in ("AcquisitionFixedPoint", "SeedRetirement", "OwnerProfile", "ShiftedOwnerProfile", "CenteredOwnerProfile", "OwnerQuotientRows"):
    content = (root / (module + ".log")).read_text()
    matches = list(pattern.finditer(content))
    if not matches:
        raise SystemExit(("missing axiom reports", module))
    for match in matches:
        name, raw = match.groups()
        axioms = {s.strip() for s in (raw or "").split(",") if s.strip()}
        if not axioms <= allowed:
            raise SystemExit(("nonstandard axioms", name, axioms))
        if name.startswith("Erdos460.OwnerQuotientRows."):
            quotient_found.append(name.rsplit(".", 1)[1])
        if name.startswith("Erdos460.CenteredOwnerProfile."):
            found.append(name.rsplit(".", 1)[1])
        if name.startswith("Erdos460.ShiftedOwnerProfile."):
            shifted_found.append(name.rsplit(".", 1)[1])
        if name.startswith("Erdos460.OwnerProfile."):
            original_found.append(name.rsplit(".", 1)[1])
if len(found) != len(names) or set(found) != names:
    raise SystemExit(("wrong named audit set", found, names-set(found)))
if len(shifted_found) != len(shifted_names) or set(shifted_found) != shifted_names:
    raise SystemExit(("wrong signed-parent audits", shifted_found))
if len(original_found) != len(original_names) or set(original_found) != original_names:
    raise SystemExit(("wrong original-parent audits", original_found))
if len(quotient_found) != len(quotient_names) or set(quotient_found) != quotient_names:
    raise SystemExit(("wrong quotient-row audits", quotient_found))
print("9 centered, 8 quotient-row, 18 signed-parent, 15 original-parent named audits PASS; all imports standard only")
PY
PATH="$(dirname "$centered_checker"):$PATH" LEAN_PATH="$centered_build" "$centered_checker" -v CenteredOwnerProfile
PATH="$(dirname "$centered_checker"):$PATH" LEAN_PATH="$centered_build" "$centered_checker" -v OwnerQuotientRows
python3 research/check_centered_owner_profile.py
python3 -O research/check_centered_owner_profile.py
echo "CENTERED_AND_QUOTIENT_ROWS_EXIT=0"
