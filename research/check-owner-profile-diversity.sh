#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
profile_path="$tmp${DIVERSITY_PROFILE_EXTRA_PATH:+:$DIVERSITY_PROFILE_EXTRA_PATH}"
if [[ -n "${DIVERSITY_PROFILE_LEAN:-}" ]]; then
  profile_lean=("$DIVERSITY_PROFILE_LEAN")
  profile_checker="$(dirname "$DIVERSITY_PROFILE_LEAN")/leanchecker"
else
  profile_lean=(lean +leanprover/lean4:v4.36.0)
  profile_checker="$(dirname "$(elan which lean)")/leanchecker"
fi
"${profile_lean[@]}" --version | tee "$tmp/version.log"
grep -q 'version 4.36.0,' "$tmp/version.log"
git rev-parse HEAD
for name in AcquisitionFixedPoint SeedRetirement OwnerProfile ShiftedOwnerProfile OwnerProfileDiversity; do
  src="research/$name.lean"
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|native_decide)([^[:alnum:]_]|$)|^[[:space:]]*(axiom|constant)[[:space:]]' "$src"; then exit 1; fi
  sha256sum "$src"
  LEAN_PATH="$profile_path" "${profile_lean[@]}" -j1 -DwarningAsError=true -o "$tmp/$name.olean" "$src" | tee "$tmp/$name.log"
done
python3 - "$tmp" <<'PY'
import re, sys
from pathlib import Path
root = Path(sys.argv[1])
expected = {
  "Erdos460.OwnerProfileDiversity.": set("""mem_occupied mem_fiber actual_product_dvd_gcd_factors commonFactor_pos actual_product_le_gcd_factors fiber_product_dvd_commonFactor commonFactor_lt_envelope fiber_length_le_of_factor_lt fiber_length_le length_le_fiber_sum fiber_binary_capacity actual_binary_capacity actual_capacity_sum actual_capacity_bound actual_window_capacity hit_lt_window chronological_determinant_eq chronological_determinant_abs_lt commonFactor_chronological_lt actual_rows_binary_capacity actual_gcd_capacity_sum actual_rows_chronological_capacity sharp_capacity_control overlapping_factor_control empty_capacity_control""".split()),
  "Erdos460.ShiftedOwnerProfile.": set("""determinant_ne determinant_eq determinant_abs_lt common_dvd_determinant shifted_common_modulus_lt slots_gap_dvd prime_product_int_dvd same_owner_displacement_product_lt same_owner_displacement_power_lt displacement_abs_lt displacement_block_envelope same_owner_displacement_block_power_lt slot_displacement_index arbitrary_profile_product_dvd same_owner_arbitrary_profile_product_lt same_owner_arbitrary_profile_power_lt displacement_factor_control negative_displacement_control""".split()),
  "Erdos460.OwnerProfile.": set("""late_not_owner_dvd profile_balance profile_determinant_ne common_modulus_lt profile_gcd_lt prime_coprime_product prime_product_dvd same_slot_gap_dvd same_owner_profile_product_lt power_le_product same_owner_profile_power_lt block_envelope same_owner_block_power_lt late_target_boundary repeated_label_boundary""".split()),
}
allowed = {"propext", "Classical.choice", "Quot.sound"}
pattern = re.compile(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)")
seen = {prefix: [] for prefix in expected}
for name in ("AcquisitionFixedPoint", "SeedRetirement", "OwnerProfile", "ShiftedOwnerProfile", "OwnerProfileDiversity"):
    matches = list(pattern.finditer((root / (name + ".log")).read_text()))
    if not matches:
        raise SystemExit(("missing audits", name))
    for match in matches:
        declaration, axioms = match.groups()
        used = {a.strip() for a in (axioms or "").split(",") if a.strip()}
        if not used <= allowed:
            raise SystemExit(("nonstandard axioms", declaration, used))
        for prefix in expected:
            if declaration.startswith(prefix):
                seen[prefix].append(declaration.rsplit(".", 1)[1])
for prefix, required in expected.items():
    if len(seen[prefix]) != len(required) or set(seen[prefix]) != required:
        raise SystemExit(("wrong exact named audits", prefix, seen[prefix], required))
print("PASS 25 diversity, 18 shifted and 15 original exact named audits; all imports standard only")
PY
PATH="$(dirname "$profile_checker"):$PATH" LEAN_PATH="$profile_path" "$profile_checker" -v OwnerProfileDiversity
python3 research/check_owner_profile.py
python3 -O research/check_owner_profile.py
python3 research/check_shifted_owner_profile.py
python3 -O research/check_shifted_owner_profile.py
python3 research/check_owner_profile_diversity.py
python3 -O research/check_owner_profile_diversity.py
echo "OWNER_PROFILE_DIVERSITY_EXIT=0"
