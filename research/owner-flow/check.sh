#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
git rev-parse HEAD
lean --version | grep -F 'version 4.36.0,'
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
deps=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$tmp:$deps"
for module in AcquisitionFixedPoint SeedRetirement OwnerCuts; do
  lean -DwarningAsError=true -o "$tmp/$module.olean" "../$module.lean" > "$tmp/$module.log"
done
if grep -En '(^|[^[:alnum:]_])(sorry|admit|native_decide)([^[:alnum:]_]|$)|^[[:space:]]*(axiom|constant)[[:space:]]' WeightedHall.lean ActualOwnerFlow.lean; then exit 1; fi
lean -DwarningAsError=true -o "$tmp/WeightedHall.olean" WeightedHall.lean | tee audit.log
lean -DwarningAsError=true -o "$tmp/ActualOwnerFlow.olean" ActualOwnerFlow.lean | tee -a audit.log
python3 - <<'PY'
import re
from pathlib import Path
expected=set('cuts_of_split split_of_cuts split_iff_cuts overflow_cuts overflow_iff_cuts deficit_le_iff overflow_iff_deficit exists_at_deficit two_units_split isolated_unit complete_neighborhoods edge_selected actual_overflow_iff actual_zero_excess_iff actual_least_overflow'.split())
text=Path('audit.log').read_text()
found=[]
for name,axioms in re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",text,re.M):
    if not {x.strip() for x in axioms.split(',') if x.strip()} <= {'propext','Quot.sound','Classical.choice'}:
        raise SystemExit((name,axioms))
    found.append(name.split('.')[-1])
if 'sorryAx' in text or len(found)!=len(expected) or set(found)!=expected:
    raise SystemExit(('bad audit',found))
print('PASS fifteen named weighted Hall and actual-owner axioms audits')
PY
