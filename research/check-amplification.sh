#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
mkdir -p "$tmp/research/shift-tail"
export LEAN_PATH="$tmp"
lean --version
for m in AcquisitionFixedPoint DyadicToll PackedChallenge SharedPrimeBudget LateMoment Amplification Cascade; do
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
for module in Amplification Cascade; do
cat "$tmp/$module.log"
python3 - "$tmp/$module.log" "$module" <<'PY'
import sys, re
from pathlib import Path
module=sys.argv[2]
namespace, size = {'Amplification': ('Amplify',31), 'Cascade': ('Cascade',20)}[module]
for mod in ['AcquisitionFixedPoint','DyadicToll','PackedChallenge','SharedPrimeBudget','LateMoment','shift-tail/ShiftTail','Amplification',module]:
    src=Path('research',mod+'.lean').read_text()
    if re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b', src):
        raise SystemExit('source guard '+mod)
expected=set(re.findall(r'^theorem (\w+)',src,re.M))
seen=set()
for line in Path(sys.argv[1]).read_text().splitlines():
    m=re.fullmatch(rf"'Erdos460\.Packed\.{namespace}\.(\w+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",line)
    if not m or m[1] in seen or (m[2] and not set(m[2].split(', ')) <= {'propext','Classical.choice','Quot.sound'}):
        raise SystemExit('bad audit '+line)
    seen.add(m[1])
if len(expected)!=size or seen!=expected:
    raise SystemExit('missing audit '+str(expected^seen))
print(f'PASS {size} declarations, standard axioms only')
PY
done
python3 research/check_amplification.py
python3 -O research/check_amplification.py
if [[ ${DEEP_REPLAY:-0} == 1 ]]; then
    cd "$tmp"
    for module in Amplification Cascade; do
        leanchecker-paranoid "research.$module"
        echo "PASS paranoid"
        leanchecker --fresh "research.$module"
        echo "PASS leanchecker --fresh"
        mapfile -t names < <(cut -d"'" -f2 "$module.log")
        leanexport "research.$module" -- "${names[@]}" > amplify.ndjson
        wc -lc amplify.ndjson
        if [[ $module == Amplification ]]; then
            grep -q 'no_uniform_repair' amplify.ndjson
        else
            grep -q 'obstruction' amplify.ndjson
        fi
        con-ron --verified --jobs=3 amplify.ndjson
        con-leche --verified --jobs=3 amplify.ndjson
        if [[ $module == Amplification && -n "${AMPLIFY_EXPORT:-}" ]]; then cp amplify.ndjson "$AMPLIFY_EXPORT"; fi
    done
fi
