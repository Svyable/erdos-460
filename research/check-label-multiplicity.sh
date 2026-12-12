#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
LABEL_LEAN_BIN="${LABEL_LEAN_BIN:-lean}"
"$LABEL_LEAN_BIN" --version
git rev-parse HEAD
for module in AcquisitionFixedPoint SeedRetirement OwnerCuts PrimeTicket LabelMultiplicity; do
  "$LABEL_LEAN_BIN" -DwarningAsError=true -o "$tmp/$module.olean" "research/$module.lean" > "$tmp/$module.log"
done
cat "$tmp/LabelMultiplicity.log"
python3 - "$tmp" <<'PY'
import re, sys
from pathlib import Path
names = set("distinct_label_tickets bounded_label_fibres family_heavy_partition family_heavy_concentration assignment_family_exact bounded_assignment_multiplicity heavy_assignment_exact same_endpoint_heavy_concentration heavy_partition_control same_label_target_injective same_label_targets_nodup assigned_targets_nodup heavy_label_distinct_primes".split())
seen = []
allowed = {"propext", "Classical.choice", "Quot.sound"}
for module in ("AcquisitionFixedPoint", "SeedRetirement", "OwnerCuts", "PrimeTicket", "LabelMultiplicity"):
    source = Path("research", module + ".lean").read_text()
    if re.search(r"\b(sorry|admit|native_decide)\b|^\s*(axiom|constant)\s", source, re.M):
        raise SystemExit(("proof escape", module))
    log = Path(sys.argv[1], module + ".log").read_text()
    if "sorryAx" in log:
        raise SystemExit(("admission dependency", module))
    for name, axioms in re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$", log, re.M):
        if not {a.strip() for a in axioms.split(",") if a.strip()} <= allowed:
            raise SystemExit((name, axioms))
        if name.startswith("Erdos460.LabelMultiplicity."):
            seen.append(name.rsplit(".", 1)[-1])
if len(seen) != len(names) or set(seen) != names:
    raise SystemExit(("named audit mismatch", seen))
print("PASS thirteen exact named label-multiplicity audits")
PY
python3 research/check_label_multiplicity.py
python3 -O research/check_label_multiplicity.py
