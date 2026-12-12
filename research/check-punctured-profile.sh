#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
shift_tmp=$(mktemp -d)
trap 'rm -rf "$shift_tmp"' EXIT
if [[ -n "${SHIFTED_PROFILE_LEAN:-}" ]]; then
  shift_lean=("$SHIFTED_PROFILE_LEAN")
  shift_checker="$(dirname "$SHIFTED_PROFILE_LEAN")/leanchecker"
else
  shift_lean=(lean +leanprover/lean4:v4.36.0)
  shift_checker="$(dirname "$(elan which lean)")/leanchecker"
fi
"${shift_lean[@]}" --version | tee "$shift_tmp/version.log"
grep -q 'version 4.36.0,' "$shift_tmp/version.log"
git rev-parse HEAD
python3 - <<'PY'
import subprocess
pins = {
    "AcquisitionFixedPoint": "8f72fe48981c6466fd41659726ad9fea33f56ea1",
    "SeedRetirement": "9d75bc4bc9282acefff5fa243ea87c29263f85be",
    "OwnerProfile": "38f63461ac707eb973dab39fa567548afcaed694",
}
for module, expected in pins.items():
    got = subprocess.check_output(["git", "hash-object", f"research/{module}.lean"], text=True).strip()
    if got != expected:
        raise SystemExit(("changed pinned donor", module, expected, got))
print("Pinned donor blobs PASS")
PY
for shift_module in AcquisitionFixedPoint SeedRetirement OwnerProfile PuncturedOwnerProfile ShiftedProfileWitness; do
  shift_src="research/$shift_module.lean"
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|native_decide)([^[:alnum:]_]|$)|^[[:space:]]*(axiom|constant)[[:space:]]' "$shift_src"; then
    exit 1
  fi
  LEAN_PATH="$shift_tmp" "${shift_lean[@]}" -j1 -DwarningAsError=true \
    -o "$shift_tmp/$shift_module.olean" "$shift_src" | tee "$shift_tmp/$shift_module.log"
done
python3 research/audit_punctured_profile.py "$shift_tmp"
PATH="$(dirname "$shift_checker"):$PATH" LEAN_PATH="$shift_tmp" "$shift_checker" -v PuncturedOwnerProfile
PATH="$(dirname "$shift_checker"):$PATH" LEAN_PATH="$shift_tmp" "$shift_checker" -v ShiftedProfileWitness
python3 research/check_punctured_owner_profile.py
python3 -O research/check_punctured_owner_profile.py
printf '%s\n' 'PUNCTURED_PROFILE_EXIT=0'
