#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
multiplicity_tmp=$(mktemp -d)
trap 'rm -rf "$multiplicity_tmp"' EXIT
if [ -n "${PRIME_MULTIPLICITY_LEAN:-}" ]; then
  multiplicity_cmd=("$PRIME_MULTIPLICITY_LEAN")
else
  multiplicity_cmd=(lean +leanprover/lean4:v4.36.0)
fi
"${multiplicity_cmd[@]}" --version
git rev-parse HEAD
python3 - <<'PY'
import re
from pathlib import Path
for name in ("AcquisitionFixedPoint","SeedRetirement","OwnerCuts","PrimeTicket",
             "PrimeMultiplicity","RoughShadowControl"):
    text=Path(f"research/{name}.lean").read_text()
    if re.search(r"\b(sorry|admit|native_decide)\b|^\s*(axiom|constant)\s",text,re.M):
        raise SystemExit(f"proof escape: {name}")
print("source guard PASS")
PY
for multiplicity_module in AcquisitionFixedPoint SeedRetirement OwnerCuts PrimeTicket PrimeMultiplicity RoughShadowControl; do
  LEAN_PATH="$multiplicity_tmp" "${multiplicity_cmd[@]}" -DwarningAsError=true \
    -DmaxRecDepth=100000 -DmaxHeartbeats=4000000 \
    -o "$multiplicity_tmp/$multiplicity_module.olean" "research/$multiplicity_module.lean" \
    2>&1 | tee "$multiplicity_tmp/$multiplicity_module.log"
done
python3 - "$multiplicity_tmp" <<'PY'
import re,sys
from pathlib import Path
expected={
"Erdos460.PrimeMultiplicity":set("bounded_label_mass sum_filter_partition heavy_label_residual cofactor_slot_unique label_fibre_distinct_targets multiplicity_required".split()),
"Erdos460.RoughShadowControl":set("prime_seven prime_fortyseven actual_prefix selected_seventeen forward_rejected ledger_owner_seven ledger_target_late exact_legal_neighborhood exact_owner_neighborhood backward_hits_anchor_blocked forward_arithmetic row_window backward_no_positive_blocker backward_earlier_owners_are_zero".split())}
found={key:set() for key in expected}
allowed={"propext","Classical.choice","Quot.sound"}
for path in Path(sys.argv[1]).glob("*.log"):
    text=path.read_text()
    reports=re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",text)
    reports += [(name,"") for name in re.findall(r"'([^']+)' does not depend on any axioms",text)]
    for name,axioms in reports:
        actual={a.strip() for a in axioms.split(",") if a.strip()}
        if not actual <= allowed: raise SystemExit((name,actual))
        prefix,_,short=name.rpartition(".")
        if prefix in expected: found[prefix].add(short)
if found != expected: raise SystemExit(("missing/extra audits",expected,found))
print("20 exact new axiom audits PASS; imported closures also checked")
PY
python3 research/check_prime_multiplicity.py
python3 -O research/check_prime_multiplicity.py
python3 research/check_rough_shadow.py
python3 -O research/check_rough_shadow.py
echo PRIME_MULTIPLICITY_EXIT=0
