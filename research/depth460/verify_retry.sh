#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version
lean -DwarningAsError=true -o Depth460.olean Depth460.lean >depth.log
LEAN_PATH=. lean -DwarningAsError=true -o Retry460.olean Retry460.lean | tee retry.log
LEAN_PATH=. leanchecker -v Retry460
python3 - <<'PY'
import re
from pathlib import Path
src=Path('Retry460.lean').read_text()
names=set(re.findall(r'^#print axioms (\S+)$',src,re.M))
rows=re.findall(r"'ErdosGen.Depth460\.(\w+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",Path('retry.log').read_text())
if len(rows)!=15 or {n for n,_ in rows}!=names:
    raise SystemExit(rows)
for n,ax in rows:
    if set(a.strip() for a in ax.split(',') if a.strip())-{'propext','Classical.choice','Quot.sound'}:
        raise SystemExit((n,ax))
if re.search(r'\b(sorry|admit|native_decide)\b',src):
    raise SystemExit('admission')
print('15 standard-only endpoint audits')
PY
# A false rough spectrum: offset 2 is not selected in the centered family.
sed 's/) ↔ a=1 ∨ a=3 := by/) ↔ a=1 ∨ a=2 := by/' Retry460.lean > BadRetry.lean
trap 'rm -f BadRetry.lean BadRetry.log' EXIT
if cmp -s Retry460.lean BadRetry.lean; then exit 1; fi
if LEAN_PATH=. lean -DwarningAsError=true BadRetry.lean >BadRetry.log 2>&1; then
  echo 'false strengthened spectrum accepted'; exit 1
fi
grep -q 'error:' BadRetry.log
echo 'false rough spectrum rejected'
python3 -O check_retry.py
