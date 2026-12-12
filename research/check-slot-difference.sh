#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
slot_tmp=$(mktemp -d)
trap 'rm -rf "$slot_tmp"' EXIT
if [[ -n "${ERDOS460_LEAN:-}" ]]; then
  slot_lean=("$ERDOS460_LEAN")
  slot_checker="$(dirname "$ERDOS460_LEAN")/leanchecker"
else
  slot_lean=(lean +leanprover/lean4:v4.36.0)
  slot_checker="$(dirname "$(elan which lean)")/leanchecker"
fi
"${slot_lean[@]}" --version
git rev-parse HEAD
for module in AcquisitionFixedPoint SeedRetirement OwnerProfile SlotDifference ForcedOwnerMask; do
  LEAN_PATH="$slot_tmp" "${slot_lean[@]}" -DwarningAsError=true -o "$slot_tmp/$module.olean" "research/$module.lean" | tee "$slot_tmp/$module.log"
done
python3 research/audit_slot_difference.py "$slot_tmp"
PATH="$(dirname "$slot_checker"):$PATH" LEAN_PATH="$slot_tmp" "$slot_checker" -v SlotDifference
PATH="$(dirname "$slot_checker"):$PATH" LEAN_PATH="$slot_tmp" "$slot_checker" -v ForcedOwnerMask
if [[ -f research/check_slot_difference.py ]]; then
  python3 research/check_slot_difference.py
  python3 -O research/check_slot_difference.py
fi
if [[ -f research/check_forced_owner_mask.py ]]; then
  python3 research/check_forced_owner_mask.py
  python3 -O research/check_forced_owner_mask.py
fi
echo "SLOT_DIFFERENCE_AND_FORCED_OWNER_EXIT=0"
