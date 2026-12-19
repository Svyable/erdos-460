#!/usr/bin/env bash
set -euo pipefail

repo=$(git -C "$(dirname "$0")" rev-parse --show-toplevel)
cd "$repo"
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
lake build EndpointPacketAudit 2>&1 | tee "$scratch/axioms.log"
python3 - "$scratch/axioms.log" <<'PY'
from pathlib import Path
import re
import sys

expected = {
    "survives_iff_translated_rough", "mem_verifiedRows_iff_translated_rough",
    "mass_cast", "checkSmallPacket_lt_weight", "endpointTen",
    "roughDiverges_of_eventual_packets", "verifiedMass_eq_weight", "exists_packet_iff",
    "roughDiverges_iff_eventual_packets",
    "bad_endpoint_control", "checkRowSmall_eq", "checkRow_iff", "commonCut_has_failure",
    "commonCut_sound", "lower_cut_not_all_dirty", "mixed_threshold_control", "packet_controls",
    "packet_sound", "residueProd_coprime_iff", "residueProd_eq", "smallPacket_sound",
    "wheelResidue_eq", "wheelResidue_lt", "wheel_coprime_iff",
}
allowed = {"propext", "Classical.choice", "Quot.sound"}
found = set()
log = Path(sys.argv[1]).read_text()
for match in re.finditer(r"'Erdos460\.EndpointPacket\.[^']+' (?:depends on axioms: \[.*?\]|does not depend on any axioms)", log, re.S):
    line = match.group(0).replace("\n", " ")
    row = re.fullmatch(
        r"'Erdos460\.EndpointPacket\.([^']+)' "
        r"(?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", line
    )
    if row:
        name, axioms = row.groups()
        if name in found or set(filter(None, map(str.strip, (axioms or "").split(",")))) - allowed:
            raise SystemExit(f"Invalid axiom audit: {line}")
        found.add(name)
if found != expected:
    raise SystemExit(f"Missing or unexpected audits: {sorted(found ^ expected)}")
print("Endpoint adapter: all 24 named declarations audited")
PY
lake env leanchecker EndpointPacketFinite
