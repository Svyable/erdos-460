"""Fail-closed transitive-axiom audit, including zero-axiom report form."""
import re
import sys
from pathlib import Path

NAMES = [
    "conflict_pair_budget", "nonunit_budget", "chronological_rigidity",
    "selected_nonunit_exact", "nonunit_exact", "unit_lower",
    "greedyWeight_le", "every_cost_lower_bound", "canonical_feasible",
    "feasible_iff_unit_slack", "capped_unique", "proper_prefix_unique",
    "packing_falsifier", "zero_scale_unit_slack",
]
PREFIX = "Erdos460.FractionalCover."
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

def verify(text):
    seen = {}
    for line in text.splitlines():
        match = re.fullmatch(r"'(Erdos460[.]FractionalCover[.][^']+)' depends on axioms: \[([^\]]*)\]", line)
        if match:
            name, body = match.groups()
            axioms = {v.strip() for v in body.split(",") if v.strip()}
        else:
            match = re.fullmatch(r"'(Erdos460[.]FractionalCover[.][^']+)' does not depend on any axioms", line)
            if not match:
                if "Erdos460.FractionalCover." in line and ("axiom" in line):
                    raise RuntimeError("malformed axiom report: "+line)
                continue
            name, axioms = match.group(1), set()
        if name in seen:
            raise RuntimeError("duplicate report: "+name)
        if not axioms <= ALLOWED:
            raise RuntimeError("nonstandard axioms: "+str(axioms-ALLOWED))
        seen[name] = axioms
    expected = {PREFIX+n for n in NAMES}
    if set(seen) != expected:
        raise RuntimeError("wrong declaration set: "+str(set(seen)^expected))
    return seen

valid = "\n".join("'"+PREFIX+n+"' does not depend on any axioms" for n in NAMES)
verify(valid)
bad = [
    valid.replace(valid.splitlines()[0]+"\n", "", 1),
    valid+"\n"+valid.splitlines()[0],
    valid.replace("does not depend on any axioms", "depends on axioms: [sorryAx]", 1),
    valid.replace("does not depend on any axioms", "depends on axioms: [propext", 1),
]
for text in bad:
    try:
        verify(text)
    except RuntimeError:
        pass
    else:
        raise RuntimeError("negative audit control accepted")
source = Path("research/causal-cover/FractionalCover.lean").read_text()
if re.search(r"\b(sorry|admit|native_decide)\b|^\s*axiom\b", source, re.M):
    raise RuntimeError("forbidden proof escape in source")
seen = verify(Path(sys.argv[1]).read_text())
print(f"PASS: {len(seen)} named axiom reports; four negative audit controls")
