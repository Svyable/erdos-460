#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
git rev-parse HEAD
lean --version | grep -F 'version 4.36.0,'
if grep -En '(^|[^[:alnum:]_])(sorry|admit|native_decide)([^[:alnum:]_]|$)|^[[:space:]]*(axiom|constant)[[:space:]]' WeightedHall.lean; then exit 1; fi
lake env lean -DwarningAsError=true -o WeightedHall.olean WeightedHall.lean | tee audit.log
python3 - <<'PY'
import re
from pathlib import Path
expected=set('cuts_of_split split_of_cuts split_iff_cuts overflow_cuts overflow_iff_cuts deficit_le_iff overflow_iff_deficit exists_at_deficit two_units_split isolated_unit'.split())
text=Path('audit.log').read_text()
found=[]
for name,axioms in re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",text,re.M):
    if not {x.strip() for x in axioms.split(',') if x.strip()} <= {'propext','Quot.sound','Classical.choice'}:
        raise SystemExit((name,axioms))
    found.append(name.split('.')[-1])
if 'sorryAx' in text or len(found)!=len(expected) or set(found)!=expected:
    raise SystemExit(('bad audit',found))
print('PASS ten named WeightedHall axioms audits')
PY
