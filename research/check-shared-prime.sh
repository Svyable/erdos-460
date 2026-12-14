#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
mkdir -p "$tmp/research"
export LEAN_PATH="$tmp"
lean --version
for m in AcquisitionFixedPoint DyadicToll PackedChallenge SharedPrimeBudget; do
  lean -DwarningAsError=true -o "$tmp/research/$m.olean" "research/$m.lean" > "$tmp/$m.log" || { cat "$tmp/$m.log"; exit 1; }
  (cd "$tmp"; leanchecker "research.$m")
  echo "PASS $m build + kernel"
done
cat "$tmp/SharedPrimeBudget.log"
python3 - "$tmp/SharedPrimeBudget.log" <<'PY'
import sys, re
from pathlib import Path
base=Path('research')
for mod in ['AcquisitionFixedPoint','DyadicToll','PackedChallenge','SharedPrimeBudget']:
    src=(base/(mod+'.lean')).read_text()
    if re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b', src):
        raise SystemExit('source guard '+mod)
expected=set(re.findall(r'^theorem (\w+)',src,re.M))
seen=set()
for line in Path(sys.argv[1]).read_text().splitlines():
    m=re.fullmatch(r"'Erdos460\.Packed\.Shared\.(\w+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",line)
    if not m or m[1] in seen or (m[2] and not set(m[2].split(', ')) <= {'propext','Classical.choice','Quot.sound'}):
        raise SystemExit('bad audit '+line)
    seen.add(m[1])
if len(expected)!=53 or seen!=expected:
    raise SystemExit('missing audit '+str(expected^seen))
print('PASS 53 declarations, standard axioms only')
PY
python3 research/check_shared_prime.py
python3 -O research/check_shared_prime.py
if [[ ${DEEP_REPLAY:-0} == 1 ]]; then
    cd "$tmp"
    leanchecker-paranoid research.SharedPrimeBudget
    echo "PASS paranoid"
    leanchecker --fresh research.SharedPrimeBudget
    echo "PASS leanchecker --fresh"
    mapfile -t names < <(sed -n "s/^'\([^']*\)'.*/\1/p" SharedPrimeBudget.log)
    leanexport research.SharedPrimeBudget -- "${names[@]}" > shared.ndjson
    wc -lc shared.ndjson
    grep -q 'gain_vs_prefix' shared.ndjson
    con-ron --verified --jobs=3 shared.ndjson
    con-leche --verified --jobs=3 shared.ndjson
fi
