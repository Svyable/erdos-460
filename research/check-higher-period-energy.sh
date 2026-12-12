#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
test "$(cat lean-toolchain)" = "leanprover/lean4:v4.36.0"
lean_exec="${ERDOS460_LEAN_BIN:-lean}"
lean_exec="$(command -v "$lean_exec")"
version="$("$lean_exec" --version)"
printf '%s\n' "$version"
[[ "$version" == *"version 4.36.0,"* ]]
git rev-parse HEAD
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
export PATH="$(dirname "$lean_exec"):$PATH"
modules=(AcquisitionFixedPoint SeedRetirement OwnerCuts PrimeTicket PrimeReuseCore SupportDeadlines SupportReuseBridge CoreCorridorFalsifier FarPeriodEnergy HigherPeriodEnergy)
for module in "${modules[@]}"; do
  python3 - "research/$module.lean" <<'PY'
from pathlib import Path
import re,sys
s=Path(sys.argv[1]).read_text()
if re.search(r"\b(?:sorry|admit|native_decide)\b|(?m:^\s*(?:axiom|constant)\s+)",s):
    raise SystemExit("forbidden proof escape: "+sys.argv[1])
PY
  if ! "$lean_exec" -j1 -DwarningAsError=true -o "$tmp/$module.olean" "research/$module.lean" >"$tmp/$module.log" 2>&1; then
    cat "$tmp/$module.log"
    exit 1
  fi
  echo "PASS $module"
done
cat "$tmp/HigherPeriodEnergy.log"
python3 - "$tmp" <<'PY'
from pathlib import Path
import re,sys
root=Path(sys.argv[1])
prefix="Erdos460.HigherPeriodEnergy."
src=Path("research/HigherPeriodEnergy.lean").read_text()
names=re.findall(r"^theorem (\w+'?)",src,re.M)
expected={prefix+n for n in names}
if len(expected)!=len(names) or len(expected)!=35:
    raise SystemExit(("unexpected theorem inventory",len(expected)))
pattern=re.compile(r"^'([^\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)[ \t]*$",re.M)
allowed={"propext","Classical.choice","Quot.sound"}
actual=[]
for path in root.glob("*.log"):
    data=path.read_text()
    matches=list(pattern.finditer(data))
    starts={m.start() for m in matches}
    for m in re.finditer(r"^'[^\n]+' (?:depends|does not depend)",data,re.M):
        if m.start() not in starts:
            raise SystemExit(("malformed report",path,m.group()))
    for m in matches:
        name,ax=m.groups()
        deps={a.strip() for a in (ax or "").split(",") if a.strip()}
        if not deps<=allowed:
            raise SystemExit(("nonstandard dependency",name,deps))
        if name.startswith(prefix):
            actual.append(name)
if set(actual)!=expected or len(actual)!=len(expected):
    raise SystemExit(("missing/duplicate audit",sorted(expected-set(actual)),actual))
print(f"PASS {len(actual)} exact new standard-only axiom audits")
PY
checker="$(dirname "$lean_exec")/leanchecker"
if [[ ! -x "$checker" ]] && command -v elan >/dev/null 2>&1; then
  checker="$(dirname "$(elan which lean)")/leanchecker"
fi
if [[ -x "$checker" ]]; then
  "$checker" -v HigherPeriodEnergy
else
  echo "Separate leanchecker not available; compiler and axiom audit completed"
fi
python3 research/check_higher_period_energy.py
python3 -O research/check_higher_period_energy.py
printf 'HIGHER_PERIOD_ENERGY_EXIT=0\n'
