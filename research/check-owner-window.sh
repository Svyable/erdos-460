#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
if [[ -n "${OWNER_WINDOW_BUILD_DIR:-}" ]]; then
  window_tmp="$OWNER_WINDOW_BUILD_DIR"
  test -d "$window_tmp"
else
  window_tmp=$(mktemp -d)
  trap 'rm -rf "$window_tmp"' EXIT
fi
window_toolchain=leanprover/lean4:v4.36.0
if [[ -n "${OWNER_WINDOW_LEAN:-}" ]]; then
  window_lean=("$OWNER_WINDOW_LEAN")
  window_checker="$(dirname "$OWNER_WINDOW_LEAN")/leanchecker"
else
  window_lean=(lean +"$window_toolchain")
  window_checker="$(dirname "$(elan which lean)")/leanchecker"
fi
"${window_lean[@]}" --version | tee "$window_tmp/version.log"
grep -q 'version 4.36.0,' "$window_tmp/version.log"
git rev-parse HEAD
for window_module in AcquisitionFixedPoint SeedRetirement OwnerProfile OwnerWindow; do
  window_source="research/$window_module.lean"
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|native_decide)([^[:alnum:]_]|$)|^[[:space:]]*(axiom|constant)[[:space:]]' "$window_source"; then
    exit 1
  fi
  LEAN_PATH="$window_tmp" "${window_lean[@]}" -DwarningAsError=true \
    -o "$window_tmp/$window_module.olean" "$window_source" | tee "$window_tmp/$window_module.log"
done
python3 research/audit_owner_window.py "$window_tmp/AcquisitionFixedPoint.log" \
  "$window_tmp/SeedRetirement.log" "$window_tmp/OwnerProfile.log" "$window_tmp/OwnerWindow.log"
PATH="$(dirname "$window_checker"):$PATH" LEAN_PATH="$window_tmp" "$window_checker" -v OwnerWindow
python3 research/check_owner_window.py
python3 -O research/check_owner_window.py
echo "OWNER_WINDOW_EXIT=0"
