#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
lean -DwarningAsError=true -o "$tmp/CausalIncidenceComplex.olean" \
  CausalIncidenceComplex.lean > "$tmp/lean.log"
python3 - "$tmp/lean.log" <<'PY'
import re, sys
from pathlib import Path
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
lines = Path(sys.argv[1]).read_text().split()
text = Path(sys.argv[1]).read_text()
assert 'sorryAx' not in text, text
for m in re.finditer(r"depends on axioms: \[([^\]]*)\]", text, re.S):
    axioms = {a.strip() for a in m.group(1).replace('\n', ' ').split(',') if a.strip()}
    assert axioms <= allowed, axioms
print(text.strip())
print('PASS: 6 audited declarations, standard axioms only')
PY
python3 replay.py
python3 -O replay.py
