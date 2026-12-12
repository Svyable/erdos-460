#!/usr/bin/env python3
"""Audit the exact core kernel source and its successful Lean axiom report."""
from pathlib import Path
import hashlib
import re
import sys

source_path = Path(sys.argv[1] if len(sys.argv) > 1 else "SignedKernelRat.lean")
log_path = Path(sys.argv[2] if len(sys.argv) > 2 else "kernel-axioms.log")
source = source_path.read_text()
log = log_path.read_text()
expected = [
    "Erdos460.SignedKernelRat.weighted_positiveSum_nonpos",
    "Erdos460.SignedKernelRat.positiveSum_dvd_indicator",
    "Erdos460.SignedKernelRat.positiveSum_divisorKernel",
    "Erdos460.SignedKernelRat.cast_nat_div_le",
    "Erdos460.SignedKernelRat.divisorFloorSum_le",
    "Erdos460.SignedKernelRat.divisor_prefix_nonpos",
    "Erdos460.SignedKernelRat.weighted_divisor_prefix_nonpos",
    "Erdos460.SignedKernelRat.nonmonotone_weight_falsifier",
    "Erdos460.SignedKernelRat.excessive_density_falsifier"
]
allowed = {"propext", "Classical.choice", "Quot.sound"}
for pattern in [
    r"\bsorry\b", r"\badmit\b", r"\bnative_decide\b",
    r"^\s*axiom\s", r"\bunsafe\b", r"\bimplemented_by\b",
    r"\bextern\b",
]:
    if re.search(pattern, source, flags=re.MULTILINE):
        raise SystemExit(f"Forbidden proof escape: {pattern}")
printed = re.findall(r"^#print axioms ([A-Za-z0-9_.]+)\s*$", source, re.MULTILINE)
if printed != expected:
    raise SystemExit(f"Export inventory changed: {printed!r}")
for name in expected:
    pattern = (
        r"'" + re.escape(name) + r"'\s+(?:"
        r"depends on axioms:\s*\[([^\]]*)\]"
        r"|does not depend on any axioms)"
    )
    matches = list(re.finditer(pattern, log, flags=re.MULTILINE))
    if len(matches) != 1:
        raise SystemExit(f"Missing or duplicate axiom report for {name}")
    axioms = set(re.findall(r"[A-Za-z_][A-Za-z0-9_.]*", matches[0].group(1) or ""))
    if not axioms <= allowed:
        raise SystemExit(f"Unexpected axioms for {name}: {sorted(axioms - allowed)}")
if "sorryAx" in log:
    raise SystemExit("Unexpected admitted proof in compiler log")
print(f"PASS: {len(expected)} exact exports; axiom allowlist satisfied.")
print(f"SHA256 {hashlib.sha256(source.encode()).hexdigest()}  {source_path}")
