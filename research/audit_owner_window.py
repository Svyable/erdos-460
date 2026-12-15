#!/usr/bin/env python3
"""Reject omissions, duplicated reports and nonstandard transitive axioms."""
import re
import sys
from pathlib import Path

NAMES = set("""shifted_determinant_ne determinant_bounds balance_dvd_distance
common_label_dvd_determinant determinant_same_difference window_factor_bounds
common_label_dvd_window same_owner_window_product_lt same_owner_window_power_lt
single_factor_falsifier late_target_zero_factor empty_window_boundary""".split())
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
        if name.startswith("Erdos460.OwnerWindow."):
            found.append(name.rsplit(".",1)[-1])
    if len(found) != len(NAMES) or set(found) != NAMES:
        raise ValueError(("named audit mismatch", found))
    return True

def main():
    good = "\n".join("'Erdos460.OwnerWindow."+name+"' does not depend on any axioms"
                     for name in sorted(NAMES))
    audit(good)
    bad = [good.replace("empty_window_boundary", "wrong_name"),
           good+"\n'Erdos460.OwnerWindow.empty_window_boundary' does not depend on any axioms",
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
    print("12 exact named window audits PASS; four negative controls rejected")

if __name__ == "__main__":
    main()
