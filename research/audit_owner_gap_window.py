#!/usr/bin/env python3
"""Reject omissions, duplicated reports and nonstandard transitive axioms."""
import re
import sys
from pathlib import Path

NAMES = set("""late_remainder_positive hit_ne_owner gap_factor_bounds
actual_label_dvd_gap actual_gap_window_product_dvd actual_gap_window_product_lt
gap_power_le_determinant_power""".split())
ALLOWED = {"propext","Classical.choice","Quot.sound"}
PATTERN = re.compile(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)")

def audit(text):
    found = []
    matches = list(PATTERN.finditer(text))
    if not matches:
        raise ValueError("no axiom reports")
    for m in matches:
        name, axioms = m.groups()
        actual = {s.strip() for s in (axioms or "").split(",") if s.strip()}
        if not actual <= ALLOWED:
            raise ValueError(("nonstandard axiom", name, actual))
        if name.startswith("Erdos460.OwnerGapWindow."):
            found.append(name.rsplit(".",1)[-1])
    if len(found) != len(NAMES) or set(found) != NAMES:
        raise ValueError(("named audit mismatch", found))
    return True

def main():
    good = "\n".join("'Erdos460.OwnerGapWindow."+name+"' does not depend on any axioms"
                     for name in sorted(NAMES))
    audit(good)
    bad = [good.replace("gap_power_le_determinant_power", "wrong_name"),
           good+"\n'Erdos460.OwnerGapWindow.gap_power_le_determinant_power' does not depend on any axioms",
           good.replace("does not depend on any axioms", "depends on axioms: [sorryAx]",1),
           good.replace("does not depend on any axioms", "depends on axioms: [unreviewed]",1)]
    for value in bad:
        try:
            audit(value)
        except ValueError:
            pass
        else:
            raise RuntimeError("negative audit control accepted")
    audit("\n".join(Path(path).read_text() for path in sys.argv[1:]))
    print("7 exact named gap audits PASS; four negative controls rejected")

if __name__ == "__main__":
    main()
