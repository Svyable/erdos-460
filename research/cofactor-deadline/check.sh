#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
(cd ..; lean -DwarningAsError=true -o "$tmp/AcquisitionFixedPoint.olean" AcquisitionFixedPoint.lean) > "$tmp/parent.log"
export LEAN_PATH="$tmp"
for module in DeadlineEnvelope ExactQuestions Controls; do
  lean -DwarningAsError=true -o "$tmp/$module.olean" "$module.lean" | tee "$tmp/$module.log"
done
python3 - "$tmp" <<'PY'
import re
import sys
from pathlib import Path
tmp=Path(sys.argv[1])
expected=set()
seen=set()
for module,namespace in [('DeadlineEnvelope','DeadlineEnvelope'),
                         ('ExactQuestions','ExactQuestions'),
                         ('Controls','DeadlineControls')]:
    source=Path(module+'.lean').read_text()
    if re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',source,re.M):
        raise SystemExit('forbidden proof escape: '+module)
    expected.update('Erdos460.'+namespace+'.'+name for name in
                    re.findall(r'^#print axioms (\w+)$',source,re.M))
    for line in (tmp/(module+'.log')).read_text().splitlines():
        m=re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",line)
        if not m:
            raise SystemExit('unexpected audit line: '+line)
        axioms=set(m[2].split(', ')) if m[2] else set()
        if not axioms <= {'propext','Classical.choice','Quot.sound'} or m[1] in seen:
            raise SystemExit('invalid audit: '+line)
        seen.add(m[1])
if seen!=expected:
    raise SystemExit('missing or extra declarations: '+str(expected^seen))
print(f'PASS: {len(seen)} audited declarations; standard axioms only')
PY
(cd "$tmp"; leanchecker DeadlineEnvelope; leanchecker ExactQuestions; leanchecker Controls)
echo "PASS: independent leanchecker replay"
python3 replay.py
python3 -O replay.py
