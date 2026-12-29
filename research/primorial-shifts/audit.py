"""Fail closed if any named theorem or axiom check is absent."""
import re
import sys
from pathlib import Path

source = Path(sys.argv[1]).read_text()
log = Path(sys.argv[2]).read_text()
prefix = "Erdos460.PrimorialShifts."
required = {"rough_iff_no_small_prime", "backward_prime_iff",
            "backward_prime_survives", "backward_prime_packet_le_weight",
            "backward_complementary_multiplier", "multiplier_offset_budget",
            "forward_dead_band", "forward_prefix", "forward_unit",
            "forward_diagonal_not_rough", "forward_iff",
            "missing_two_kills_odd_prime_probe"}
audits = re.findall(r"^#print axioms (\w+)$", source, re.M)
if len(audits) != len(required) or set(audits) != required:
    raise SystemExit("missing or duplicate audit declaration")
if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b", source):
    raise SystemExit("disallowed proof source token")
rows = re.findall(
    r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
    log, re.S)
if len(rows) != len(required) or {n for n, _ in rows} != {prefix+n for n in required}:
    raise SystemExit("incomplete audit log")
allowed = {"propext", "Classical.choice", "Quot.sound"}
for n, row in rows:
    if {x.strip() for x in row.split(",") if x.strip()} - allowed:
        raise SystemExit(f"forbidden axiom in {n}: {row}")
print(f"AXIOM_AUDIT_PASS: {len(rows)} exact named declarations")
