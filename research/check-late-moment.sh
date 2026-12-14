#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
mkdir -p "$tmp/research"
export LEAN_PATH="$tmp"
lean --version
for m in AcquisitionFixedPoint DyadicToll PackedChallenge LateMoment; do
  lean -DwarningAsError=true -o "$tmp/research/$m.olean" "research/$m.lean" > "$tmp/$m.log" || { cat "$tmp/$m.log"; exit 1; }
  (cd "$tmp"; leanchecker "research.$m")
  echo "PASS $m build + kernel"
done
cat "$tmp/LateMoment.log"
python3 - "$tmp/LateMoment.log" <<'PY'
import sys, re
from pathlib import Path
for mod in ['AcquisitionFixedPoint','DyadicToll','PackedChallenge','LateMoment']:
    src=Path('research',mod+'.lean').read_text()
    if re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b', src):
        raise SystemExit('source guard '+mod)
expected=set(re.findall(r'^theorem (\w+)',src,re.M))
seen=set()
for line in Path(sys.argv[1]).read_text().splitlines():
    m=re.fullmatch(r"'Erdos460\.Packed\.Late\.(\w+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",line)
    if not m or m[1] in seen or (m[2] and not set(m[2].split(', ')) <= {'propext','Classical.choice','Quot.sound'}):
        raise SystemExit('bad audit '+line)
    seen.add(m[1])
if len(expected)!=18 or seen!=expected:
    raise SystemExit('missing audit '+str(expected^seen))
print('PASS 18 declarations, standard axioms only')
PY
python3 research/check_late_moment.py
python3 -O research/check_late_moment.py
if [[ ${DEEP_REPLAY:-0} == 1 ]]; then
    cd "$tmp"
    leanchecker-paranoid research.LateMoment
    echo "PASS paranoid"
    leanchecker --fresh research.LateMoment
    echo "PASS leanchecker --fresh"
    mapfile -t names < <(cut -d"'" -f2 LateMoment.log)
    leanexport research.LateMoment -- "${names[@]}" > late.ndjson
    wc -lc late.ndjson
    grep -q 'moving_moment' late.ndjson
    con-ron --verified --jobs=3 late.ndjson
    con-leche --verified --jobs=3 late.ndjson
    if [[ -n "${LATE_EXPORT:-}" ]]; then cp late.ndjson "$LATE_EXPORT"; fi
fi
