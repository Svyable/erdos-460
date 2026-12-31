"""Require every printed declaration to use only standard axioms."""
from pathlib import Path
import re
import sys

source_root, log_root = map(Path, sys.argv[1:3])
allowed = {"propext", "Classical.choice", "Quot.sound"}
for module in sys.argv[3:]:
    source = (source_root / (module + ".lean")).read_text()
    names = re.findall(r"^#print axioms ([\w.]+)$", source, re.M)
    if not names or len(names) != len(set(names)):
        raise SystemExit("Missing or duplicate requested axiom audits: " + module)
    if re.search(r"\b(sorry|admit|sorryAx|native_decide|unsafe)\b", source):
        raise SystemExit("Forbidden proof escape: " + module)
    log = (log_root / (module + ".log")).read_text()
    rows = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", log, re.S)
    found = {}
    for name, axioms in rows:
        short = name.rsplit(".", 1)[-1]
        if short in found:
            raise SystemExit("Duplicate axiom report: " + name)
        found[short] = {a.strip() for a in axioms.split(",") if a.strip()}
    expected = {name.rsplit(".", 1)[-1] for name in names}
    if set(found) != expected:
        raise SystemExit("Missing/extra axiom reports in " + module + ": " + repr(found))
    bad = {name: ax - allowed for name, ax in found.items() if ax - allowed}
    if bad:
        raise SystemExit("Unexpected axioms: " + repr(bad))
    print("PASS", module, len(found), "named standard-axiom audits")
