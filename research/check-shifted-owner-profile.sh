#!/usr/bin/env bash
set -euo pipefail
repo_dir="$(cd -- "$(dirname -- "$0")/.." && pwd)"
cd "$repo_dir"
if [[ -n "${SHIFTED_OWNER_LEAN_BIN:-}" ]]; then
  lean_cmd=("$SHIFTED_OWNER_LEAN_BIN")
else
  lean_cmd=(lean +leanprover/lean4:v4.36.0)
fi
"${lean_cmd[@]}" --version | grep -F 'version 4.36.0'
if git rev-parse --show-toplevel >/dev/null 2>&1; then git rev-parse HEAD; fi
audit_dir="$(mktemp -d)"
trap 'rm -rf "$audit_dir"' EXIT
for module in AcquisitionFixedPoint SeedRetirement FarOwnerTariff OwnerProfile ShiftedOwnerProfile; do
  source_file="research/$module.lean"
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|native_decide)([^[:alnum:]_]|$)|^[[:space:]]*(axiom|constant)[[:space:]]' "$source_file"; then
    exit 1
  fi
  LEAN_PATH="$audit_dir" "${lean_cmd[@]}" -DwarningAsError=true \
    -o "$audit_dir/$module.olean" "$source_file" | tee "$audit_dir/$module.log"
done
python3 - "$audit_dir" <<'PY'
from pathlib import Path
import re, sys
expected = {
    "FarOwnerTariff": set("positive_owner_row_card positive_owner_weighted_cap far_reciprocal_scaled sum_scaled_tariffs".split()),
    "OwnerProfile": set("late_not_owner_dvd profile_balance profile_determinant_ne common_modulus_lt profile_gcd_lt prime_coprime_product prime_product_dvd same_slot_gap_dvd same_owner_profile_product_lt power_le_product same_owner_profile_power_lt block_envelope same_owner_block_power_lt late_target_boundary repeated_label_boundary".split()),
    "ShiftedOwnerProfile": set("shifted_determinant_ne shifted_common_modulus_lt shifted_slot_gaps_dvd same_owner_shifted_product_lt same_owner_shifted_power_lt nonzero_shift_boundary".split()),
}
allowed = {"propext", "Classical.choice", "Quot.sound"}
for module, names in expected.items():
    log = (Path(sys.argv[1]) / (module + ".log")).read_text()
    seen = {}
    for name, axioms in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", log):
        seen[name] = {a.strip() for a in axioms.split(",") if a.strip()}
    for name in re.findall(r"'([^']+)' does not depend on any axioms", log):
        seen[name] = set()
    qualified = {"Erdos460." + module + "." + name for name in names}
    if set(seen) != qualified:
        raise SystemExit(("missing or extra audits", module, qualified-set(seen), set(seen)-qualified))
    for name, axioms in seen.items():
        if not axioms <= allowed:
            raise SystemExit(("unexpected axioms", name, axioms))
    print(module, len(names), "named standard-axiom audits PASS")
PY
python3 research/check_far_owner_tariff.py
python3 -O research/check_far_owner_tariff.py
python3 research/check_shifted_owner_profile.py
python3 -O research/check_shifted_owner_profile.py
