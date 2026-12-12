#!/usr/bin/env bash
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
test "$(git hash-object research/AcquisitionFixedPoint.lean)" = 8f72fe48981c6466fd41659726ad9fea33f56ea1
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp research/AcquisitionFixedPoint.lean research/rectangular-reuse/RectangularReuse.lean "$tmp/"
(
  cd "$tmp"
  export LEAN_PATH=.
  lean -DwarningAsError=true -o AcquisitionFixedPoint.olean AcquisitionFixedPoint.lean
  lean -DwarningAsError=true -DautoImplicit=false RectangularReuse.lean | tee audit.log
  python3 - <<'PY'
import re
from pathlib import Path
s=Path('audit.log').read_text()
source=Path('RectangularReuse.lean').read_text()
names=re.findall(r'^#print axioms (Erdos460\.Acquisition\.RectangularReuse\.\w+)',source,re.M)
assert len(names)==18
for name in names:
    m=re.search(re.escape("'"+name+"'")+r" depends on axioms:\s*\[([^\]]*)\]",s)
    if m is None:
        if "'"+name+"' does not depend on any axioms" not in s:
            raise SystemExit('missing '+name)
        axioms=set()
    else:
        axioms={a.strip() for a in m.group(1).split(',') if a.strip()}
    if not axioms <= {'propext','Classical.choice','Quot.sound'}:
        raise SystemExit(str((name,axioms)))
    print(name,sorted(axioms))
print("18 declarations audited")
PY
  if grep -nE '\b(sorry|admit|native_decide)\b|^[[:space:]]*axiom[[:space:]]' RectangularReuse.lean; then exit 1; fi
)
python3 research/rectangular-reuse/replay.py
python3 -O research/rectangular-reuse/replay.py
