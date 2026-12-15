#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
toolchain=leanprover/lean4:v4.36.0
if [[ -n "${PROFILE_DIAGONALS_LEAN:-}" ]]; then
  diagonal_lean=("$PROFILE_DIAGONALS_LEAN")
  diagonal_checker="$(dirname "$PROFILE_DIAGONALS_LEAN")/leanchecker"
else
  diagonal_lean=(lean +"$toolchain")
  diagonal_checker="$(dirname "$(elan which lean)")/leanchecker"
fi
"${diagonal_lean[@]}" --version | tee "$tmp/version.log"
grep -q 'version 4.36.0,' "$tmp/version.log"
git rev-parse HEAD
modules=(AcquisitionFixedPoint SeedRetirement OwnerProfile ProfileDiagonals)
for name in "${modules[@]}"; do
  src="research/$name.lean"
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|native_decide)([^[:alnum:]_]|$)|^[[:space:]]*(axiom|constant)[[:space:]]' "$src"; then
    exit 1
  fi
  LEAN_PATH="$tmp" "${diagonal_lean[@]}" -DwarningAsError=true -o "$tmp/$name.olean" "$src" | tee "$tmp/$name.log"
done
python3 - "$tmp" <<'PY'
import re, sys
from pathlib import Path
names = set("""distance_pos distance_lt dvd_distance_of_mod_eq shifted_sides_ne determinant_pos determinant_lt slot_difference_dvd dvd_product_of_mem product_pos product_le_power same_owner_resultant_dvd same_owner_diagonal_product_le canonical_length canonical_size canonical_covers all_profiles_product_le all_profiles_power_le mixed_profile_control target_freshness_control empty_profile_control""".split())
allowed = {"propext", "Classical.choice", "Quot.sound"}
pattern = re.compile(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)")
found = []
for name in ["AcquisitionFixedPoint", "SeedRetirement", "OwnerProfile", "ProfileDiagonals"]:
    text = (Path(sys.argv[1])/(name+".log")).read_text()
    matches = list(pattern.finditer(text))
    if not matches:
        raise SystemExit(("no axiom reports", name))
    for match in matches:
        decl, ax = match.groups()
        actual = {x.strip() for x in (ax or "").split(",") if x.strip()}
        if not actual <= allowed:
            raise SystemExit(("nonstandard axioms", decl, actual))
        if decl.startswith("Erdos460.ProfileDiagonals."):
            found.append(decl.rsplit(".", 1)[1])
if len(found) != len(names) or set(found) != names:
    raise SystemExit(("wrong named audits", found, names-set(found)))
print("20 exact named diagonal audits PASS; imported core reports standard only")
PY
PATH="$(dirname "$diagonal_checker"):$PATH" LEAN_PATH="$tmp" "$diagonal_checker" -v ProfileDiagonals
node research/check_owner_slot_resultant.mjs
echo "PROFILE_DIAGONALS_EXIT=0"
