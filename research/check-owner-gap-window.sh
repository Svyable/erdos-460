#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
if [[ -n "${OWNER_WINDOW_BUILD_DIR:-}" ]]; then
  gap_build="$OWNER_WINDOW_BUILD_DIR"
  test -d "$gap_build"
else
  gap_build=$(mktemp -d)
  trap 'rm -rf "$gap_build"' EXIT
fi
if [[ -n "${OWNER_WINDOW_LEAN:-}" ]]; then
  gap_lean=("$OWNER_WINDOW_LEAN")
  gap_checker="$(dirname "$OWNER_WINDOW_LEAN")/leanchecker"
else
  gap_lean=(lean +leanprover/lean4:v4.36.0)
  gap_checker="$(dirname "$(elan which lean)")/leanchecker"
fi
"${gap_lean[@]}" --version | tee "$gap_build/gap-version.log"
grep -q 'version 4.36.0,' "$gap_build/gap-version.log"
git rev-parse HEAD
for gap_module in AcquisitionFixedPoint SeedRetirement OwnerProfile OwnerWindow OwnerGapWindow; do
  gap_source="research/$gap_module.lean"
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|native_decide)([^[:alnum:]_]|$)|^[[:space:]]*(axiom|constant)[[:space:]]' "$gap_source"; then
    exit 1
  fi
  LEAN_PATH="$gap_build" "${gap_lean[@]}" -DwarningAsError=true \
    -o "$gap_build/$gap_module.olean" "$gap_source" | tee "$gap_build/$gap_module.log"
done
python3 research/audit_owner_gap_window.py "$gap_build/AcquisitionFixedPoint.log" \
  "$gap_build/SeedRetirement.log" "$gap_build/OwnerProfile.log" \
  "$gap_build/OwnerWindow.log" "$gap_build/OwnerGapWindow.log"
PATH="$(dirname "$gap_checker"):$PATH" LEAN_PATH="$gap_build" "$gap_checker" -v OwnerGapWindow
python3 research/check_owner_gap_window.py
python3 -O research/check_owner_gap_window.py
echo "OWNER_GAP_WINDOW_EXIT=0"
