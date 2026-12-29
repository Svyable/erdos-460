"""Require every transported theorem to use only standard axioms."""

import pathlib
import re
import sys

names = {
    "divisor_of_lost_offset",
    "transport_dichotomy",
    "card_lost_le_chargePairs",
    "roughTail_le_chargePairs",
    "roughTail_le_log_budget",
    "bounded_endpoint_backward",
    "roughTail_eq_translated",
    "forcedWeight_bounded_backward",
}
standard = {"propext", "Classical.choice", "Quot.sound"}
found = {}
log = pathlib.Path(sys.argv[1]).read_text()
for name, axioms in re.findall(
    r"'Erdos460\.RoughTransport\.(\w+)' depends on axioms: \[([^\]]*)\]", log
):
    if name in found:
        raise SystemExit(f"Duplicate axiom audit: {name}")
    found[name] = {a.strip() for a in axioms.split(",") if a.strip()}
if found.keys() != names:
    raise SystemExit(f"Unexpected audit names: {found.keys() ^ names}")
for name, axioms in found.items():
    if axioms - standard:
        raise SystemExit(f"Unexpected axioms in {name}: {axioms - standard}")
print(f"Standard axioms only: {len(found)} theorems")
