#!/usr/bin/env bash
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
bin="${ERDOS460_LEAN_BIN:-lean}"
"$bin" --version | tee "$tmp/version"
grep -q 'version 4.36.0,' "$tmp/version"
git rev-parse HEAD
mods=(AcquisitionFixedPoint SeedRetirement OwnerCuts PrimeTicket PrimeReuseCore SupportDeadlines OwnerDeficiencyCore OwnerDeficiencyWitness)
for m in "${mods[@]}"; do
  file="research/$m.lean"
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|native_decide)([^[:alnum:]_]|$)|^[[:space:]]*(axiom|constant)[[:space:]]' "$file"; then exit 1; fi
  "$bin" -j1 -DwarningAsError=true -o "$tmp/$m.olean" "$file" | tee "$tmp/$m.log"
done
python3 - "$tmp" <<'PY'
import re,sys
from pathlib import Path
d=Path(sys.argv[1])
pattern=re.compile(r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)$",re.M)
allowed={"propext","Classical.choice","Quot.sound"}
expected={
 "OwnerDeficiencyCore":set("mass_split cut_filter_eq cheap_owner_cut cheap_owner_allCuts_iff mixed_subset mixed_used_incident mixed_nodup mixed_terminal_exists mixed_scaled_cut mixed_global_cut primeEdge_iff ownerEdge_iff actualOwners_nodup legal_owner_in_inventory actual_mixed_core rowSum_sublist mixed_sublist terminal_survives terminal_unique".split()),
 "OwnerDeficiencyWitness":set("greedy116 owner_times E_exact O_exact one_pass_not_terminal mixed_trace overlapping_owner_control".split()),
}
for log in d.glob("*.log"):
    matches=pattern.findall(log.read_text())
    if not matches: raise SystemExit(("no audits",log))
    for name,ax in matches:
        if not {x.strip() for x in ax.split(",") if x.strip()}<=allowed:
            raise SystemExit(("unsafe",name,ax))
    if log.stem in expected:
        names=[name.rsplit(".",1)[1] for name,_ in matches]
        if set(names)!=expected[log.stem] or len(names)!=len(expected[log.stem]):
            raise SystemExit(("audit mismatch",log,names))
        print(log.stem,len(names),"named standard-only audits")
print("26 new named audits PASS; all imported reports standard only")
PY
checker="$(dirname "$(elan which lean)")/leanchecker"
"$checker" -v OwnerDeficiencyCore
"$checker" -v OwnerDeficiencyWitness
python3 research/owner-deficiency-core/replay.py
python3 -O research/owner-deficiency-core/replay.py
echo OWNER_DEFICIENCY_CORE_EXIT=0
