#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lean_exec="${ERDOS460_LEAN_BIN:-lean}"
lean_exec="$(command -v "$lean_exec")"
proof_dir="$(mktemp -d)"
trap 'rm -rf "$proof_dir"' EXIT
export LEAN_PATH="$proof_dir"
export PATH="$(dirname "$lean_exec"):$PATH"
test "$(cat lean-toolchain)" = "leanprover/lean4:v4.36.0"
lean_version="$("$lean_exec" --version)"
printf '%s\n' "$lean_version"
[[ "$lean_version" == *"version 4.36.0,"* ]]
git rev-parse HEAD
modules=(AcquisitionFixedPoint SeedRetirement OwnerCuts PrimeTicket PrimeReuseCore SupportDeadlines SupportReuseBridge NearPeriodBudget CoreCorridorFalsifier)
for module in "${modules[@]}"; do
  file="research/$module.lean"
  python3 - "$file" <<'PY'
from pathlib import Path
import re, sys
source = Path(sys.argv[1]).read_text()
for pattern in (r"\b(?:sorry|admit|native_decide)\b",
                r"(?m)^\s*(?:axiom|constant)\s+"):
    if re.search(pattern, source):
        raise SystemExit("Forbidden proof escape in " + sys.argv[1])
PY
  printf 'Compiling %s\n' "$module"
  if ! "$lean_exec" -j1 -DwarningAsError=true -o "$proof_dir/$module.olean" "$file" > "$proof_dir/$module.log" 2>&1; then
    cat "$proof_dir/$module.log"
    exit 1
  fi
done
cat "$proof_dir/PrimeReuseCore.log" "$proof_dir/SupportDeadlines.log" "$proof_dir/SupportReuseBridge.log" "$proof_dir/NearPeriodBudget.log" "$proof_dir/CoreCorridorFalsifier.log"
python3 research/audit_support_reuse.py "$proof_dir"
if command -v leanchecker >/dev/null 2>&1; then
  leanchecker -v PrimeReuseCore > "$proof_dir/reuse-kernel.log"
  leanchecker -v SupportDeadlines > "$proof_dir/support-kernel.log"
  leanchecker -v SupportReuseBridge > "$proof_dir/bridge-kernel.log"
  leanchecker -v NearPeriodBudget > "$proof_dir/near-period-kernel.log"
  leanchecker -v CoreCorridorFalsifier > "$proof_dir/falsifier-kernel.log"
  cat "$proof_dir/reuse-kernel.log" "$proof_dir/support-kernel.log" "$proof_dir/bridge-kernel.log" "$proof_dir/near-period-kernel.log" "$proof_dir/falsifier-kernel.log"
fi
python3 research/check_prime_reuse_core.py
python3 -O research/check_prime_reuse_core.py
python3 research/support-deadlines/replay.py
python3 -O research/support-deadlines/replay.py
python3 research/check_near_period_budget.py
python3 -O research/check_near_period_budget.py
printf 'SUPPORT_REUSE_EXIT=0\n'
