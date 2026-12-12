#!/usr/bin/env python3
"""Require every named transitive report, and reject nonstandard axioms."""
from pathlib import Path
import re
import sys

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REPORT = re.compile(r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)$", re.M)


def audit(text, expected):
    matches = list(REPORT.finditer(text))
    names = [m[1] for m in matches]
    if len(names) != len(expected) or set(names) != set(expected):
        raise ValueError(("missing, duplicate or unexpected reports", names, expected))
    for m in matches:
        actual = {a.strip() for a in (m[2] or "").split(",") if a.strip()}
        if not actual <= ALLOWED:
            raise ValueError(("nonstandard axioms", m[1], actual))


def controls():
    audit("'X' does not depend on any axioms", ["X"])
    audit("'X' depends on axioms: [propext, Classical.choice, Quot.sound]", ["X"])
    bad = ["", "'X' depends on axioms: [sorryAx]",
           "'X' depends on axioms: [UserAssumption]",
           "'X' does not depend on any axioms\n'X' does not depend on any axioms"]
    for text in bad:
        try:
            audit(text, ["X"])
        except ValueError:
            continue
        raise ValueError(("unsafe audit accepted", text))


controls()
logdir = Path(sys.argv[1])
modules = ["AcquisitionFixedPoint", "SeedRetirement", "OwnerProfile",
           "PuncturedOwnerProfile", "ShiftedProfileWitness"]
counts = {}
for module in modules:
    source = Path(f"research/{module}.lean").read_text()
    ns = re.search(r"^namespace ([\w.]+)$", source, re.M).group(1)
    names = re.findall(r"^#print axioms ([\w.]+)$", source, re.M)
    if not names:
        raise ValueError(("source contains no named audits", module))
    expected = [name if name.startswith(ns + ".") else ns + "." + name for name in names]
    audit((logdir / f"{module}.log").read_text(), expected)
    counts[module] = len(expected)
print("Exact named transitive audits PASS:", counts)
print("Four unsafe/malformed audit controls rejected")
