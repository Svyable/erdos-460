#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
mkdir -p "$tmp/research/shift-tail"
export LEAN_PATH="$tmp"
lean --version
for m in AcquisitionFixedPoint DyadicToll PackedChallenge SharedPrimeBudget LateMoment Amplification; do
  if [[ "$m" == Amplification ]]; then
    # ShiftTail was written with the flat module name. Re-export the identical
    # compiled AcquisitionFixedPoint, never a second copy of the definitions.
    echo 'import research.AcquisitionFixedPoint' > "$tmp/AcquisitionFixedPoint.lean"
    (cd "$tmp"; lean -DwarningAsError=true -o AcquisitionFixedPoint.olean AcquisitionFixedPoint.lean)
    lean -DwarningAsError=true -o "$tmp/research/shift-tail/ShiftTail.olean" research/shift-tail/ShiftTail.lean > "$tmp/shift.log"
    (cd "$tmp"; leanchecker 'research.«shift-tail».ShiftTail')
  fi
  lean -DwarningAsError=true -o "$tmp/research/$m.olean" "research/$m.lean" > "$tmp/$m.log" || { cat "$tmp/$m.log"; exit 1; }
  (cd "$tmp"; leanchecker "research.$m")
  echo "PASS $m build + kernel"
done
cat "$tmp/Amplification.log"
python3 - "$tmp/Amplification.log" <<'PY'
import sys, re
from pathlib import Path
for mod in ['AcquisitionFixedPoint','DyadicToll','PackedChallenge','SharedPrimeBudget','LateMoment','shift-tail/ShiftTail','Amplification']:
    src=Path('research',mod+'.lean').read_text()
    if re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b', src):
        raise SystemExit('source guard '+mod)
expected=set(re.findall(r'^theorem (\w+)',src,re.M))
seen=set()
for line in Path(sys.argv[1]).read_text().splitlines():
    m=re.fullmatch(r"'Erdos460\.Packed\.Amplify\.(\w+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",line)
    if not m or m[1] in seen or (m[2] and not set(m[2].split(', ')) <= {'propext','Classical.choice','Quot.sound'}):
        raise SystemExit('bad audit '+line)
    seen.add(m[1])
if len(expected)!=31 or seen!=expected:
    raise SystemExit('missing audit '+str(expected^seen))
print('PASS 31 declarations, standard axioms only')
PY
python3 research/check_amplification.py
python3 -O research/check_amplification.py
if [[ ${DEEP_REPLAY:-0} == 1 ]]; then
    cd "$tmp"
    leanchecker-paranoid research.Amplification
    echo "PASS paranoid"
    leanchecker --fresh research.Amplification
    echo "PASS leanchecker --fresh"
    mapfile -t names < <(cut -d"'" -f2 Amplification.log)
    leanexport research.Amplification -- "${names[@]}" > amplify.ndjson
    wc -lc amplify.ndjson
    grep -q 'no_uniform_repair' amplify.ndjson
    con-ron --verified --jobs=3 amplify.ndjson
    con-leche --verified --jobs=3 amplify.ndjson
    if [[ -n "${AMPLIFY_EXPORT:-}" ]]; then cp amplify.ndjson "$AMPLIFY_EXPORT"; fi
fi
