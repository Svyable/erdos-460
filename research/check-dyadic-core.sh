#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
lean --version | grep -F 'version 4.36.0,'
git rev-parse HEAD
for pass in first second; do
  mkdir "$build/$pass"
  export LEAN_PATH="$build/$pass"
  for m in AcquisitionFixedPoint SeedRetirement OwnerCuts PrimeTicket DyadicPrimeReuse DyadicCore; do
    if grep -En '(^|[^[:alnum:]_])(sorry|admit|native_decide)([^[:alnum:]_]|$)|^[[:space:]]*(axiom|constant)[[:space:]]' "research/$m.lean"; then exit 1; fi
    lean -DwarningAsError=true -o "$LEAN_PATH/$m.olean" "research/$m.lean" > "$LEAN_PATH/$m.log"
  done
done
diff -u "$build/first/DyadicCore.log" "$build/second/DyadicCore.log"
cat "$build/first/DyadicCore.log"
python3 - "$build/first" <<'PY'
import re,sys
from pathlib import Path
allowed={'propext','Classical.choice','Quot.sound'}
expected={'Erdos460.DyadicCore.core_exists','Erdos460.DyadicCore.legal_dyadic_core'}
seen=[]
for f in Path(sys.argv[1]).glob('*.log'):
    s=f.read_text()
    if 'sorryAx' in s: raise RuntimeError(f)
    for name,ax in re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",s,re.M):
        if set(filter(None,(a.strip() for a in ax.split(','))))-allowed: raise RuntimeError((name,ax))
        if name.startswith('Erdos460.DyadicCore.'): seen.append(name)
if len(seen)!=len(expected) or set(seen)!=expected: raise RuntimeError(seen)
print('PASS two named standard-only core audits')
PY
python3 research/check_dyadic_core.py
python3 -O research/check_dyadic_core.py
