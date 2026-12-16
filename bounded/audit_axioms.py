import re, sys
from pathlib import Path
s = Path(sys.argv[1]).read_text()
rows = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", s)
want = {"card_avoids_range", "card_avoids_window", "weighted_lower", "weighted_upper",
        "residue_choice_gain_le", "rough_avoids"}
got = {name.rsplit(".", 1)[-1] for name, _ in rows}
if got != want or len(rows) != len(want):
    raise SystemExit(f"audit rows mismatch: {sorted(got)}")
for name, ax in rows:
    extra = {x.strip() for x in ax.split(",")} - {"propext", "Classical.choice", "Quot.sound"}
    if extra:
        raise SystemExit(f"{name}: unexpected axioms {extra}")
print(f"{len(rows)} standard-axiom audits passed")
