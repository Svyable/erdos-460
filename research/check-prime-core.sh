#!/usr/bin/env bash
set -euo pipefail
core_repo="$(cd "$(dirname "$0")/.." && pwd)"
core_source="${PRIME_CORE_SOURCE:-$core_repo/research}"
core_tmp="$(mktemp -d)"
trap 'rm -rf "$core_tmp"' EXIT
if [ -n "${PRIME_CORE_LEAN:-}" ]; then
  core_lean=("$PRIME_CORE_LEAN")
else
  core_lean=(lean +leanprover/lean4:v4.36.0)
fi
"${core_lean[@]}" --version | grep -F 'version 4.36.0,'
python3 - "$core_source" <<'PY'
import hashlib,re,sys
from pathlib import Path
root=Path(sys.argv[1])
pins={
"AcquisitionFixedPoint":"8f72fe48981c6466fd41659726ad9fea33f56ea1",
"SeedRetirement":"9d75bc4bc9282acefff5fa243ea87c29263f85be",
"OwnerCuts":"aab46684351c66000e2b2bab5d1a4806e0fdbb06",
"PrimeTicket":"6e7cead672122014defd6efd702495c26babec07",
"PrimeMultiplicity":"7acaf6f8b094a397cfc39a7389d8c84c434d3bf2"}
for name in [*pins,"PrimeCore","PrimeCoreExamples"]:
    raw=(root/(name+".lean")).read_bytes()
    sha=hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()
    if name in pins and sha!=pins[name]:
        raise SystemExit(("dependency pin mismatch",name,sha,pins[name]))
    if re.search(r"\b(sorry|admit|native_decide)\b|^\s*(axiom|constant)\s",raw.decode(),re.M):
        raise SystemExit(("proof escape",name))
    print("SOURCE",name,sha,hashlib.sha256(raw).hexdigest())
PY
for core_module in AcquisitionFixedPoint SeedRetirement OwnerCuts PrimeTicket PrimeMultiplicity PrimeCore PrimeCoreExamples; do
  cp "$core_source/$core_module.lean" "$core_tmp/$core_module.lean"
  (
    cd "$core_tmp"
    LEAN_PATH="$core_tmp" "${core_lean[@]}" -DwarningAsError=true \
      -DmaxRecDepth=100000 -DmaxHeartbeats=4000000 \
      -o "$core_module.olean" "$core_module.lean"
  ) 2>&1 | tee "$core_tmp/$core_module.log"
done
python3 - "$core_tmp" <<'PY'
import re,sys
from pathlib import Path
expected={
"Erdos460.PrimeCore":set("core_exists legal_core_exists canonical_core_exists legal_fibre_distinct_targets".split()),
"Erdos460.PrimeCoreExamples":set("owner_at_one_61 legal_fixture_61 same_owner_low_fibres owner_at_one_73 complete_neighbors_73 genuine_two_step_cascade edge73_exact global_count_does_not_reset_by_block".split())}
found={ns:[] for ns in expected}
reports=0
for path in Path(sys.argv[1]).glob("*.log"):
    text=path.read_text()
    if "sorryAx" in text:
        raise SystemExit(("unexpected dependency",path.name))
    for name,ax in re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",text,re.M):
        reports+=1
        actual={x.strip() for x in ax.split(",") if x.strip()}
        if not actual <= {"propext","Quot.sound","Classical.choice"}:
            raise SystemExit(("nonstandard dependency",name,ax))
        ns,_,short=name.rpartition(".")
        if ns in found:
            found[ns].append(short)
for ns,wanted in expected.items():
    if set(found[ns])!=wanted or len(found[ns])!=len(wanted):
        raise SystemExit(("missing or duplicated audit",ns,found[ns]))
print("PASS 12 named new audits; all",reports,"printed dependency reports standard-only")
PY
python3 "$core_source/check_prime_core.py"
python3 -O "$core_source/check_prime_core.py"
echo "PRIME_CORE_CLEAN_BUILD_EXIT=0"
