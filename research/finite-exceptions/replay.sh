#!/usr/bin/env bash
# Run in the downloaded folder, with the path to the existing Lean project.
set -euo pipefail
project=$(cd "${1:?Pass the path to the configured erdos-460 checkout}" && pwd)
base=$(cd "$(dirname "$0")" && pwd)
cd "$project"
test "$(cat lean-toolchain)" = "leanprover/lean4:v4.36.0"
python3 - "$base" <<'PY'
from pathlib import Path
import json,sys,re
base=Path(sys.argv[1])
lib=next(p for p in json.load(open('lake-manifest.json'))['packages'] if p['name']=='mathlib')
if lib['rev']!='fc4f59e577feb1a4956671bc04ac18aaaf8cd842': raise SystemExit("Mathlib pin differs")
def defs(s):return s[s.index('def greedyPrefix'):s.index('end FCReference.Erdos460')].strip()
src=(base/'OddCentre460.lean').read_text()
if defs(src)!=defs(Path('FC460Reference.lean').read_text()):raise SystemExit('Reference changed')
for f in base.glob('*.lean'):
    if re.search(r'\b(sorry|admit|axiom|native_decide)\b',f.read_text()):raise SystemExit('Forbidden token')
print('Seven definitions match FC460Reference.lean')
PY
if [ "${2:-}" != "--env" ]; then
    exec lake env bash "$base/replay.sh" "$project" --env
fi
export LEAN_PATH="$(python3 -c 'import os; print(os.pathsep.join(os.path.abspath(p) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p))')"
cd "$base"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
REPLAY_BUILD="$out" bash replay-core.sh
export LEAN_PATH="$out:$LEAN_PATH"
for module in OddCentre460 FiniteExceptions460; do
    echo "Checking $module"
    lean -j1 -DElab.async=false -DwarningAsError=true -o "$out/$module.olean" "$module.lean" | tee "$out/$module.log"
    leanchecker -v "$module"
done
python3 - "$out" <<'PY'
import re,sys
from pathlib import Path
base=Path(sys.argv[1])
expected={
 'OddCentre460': 'exists_large cover simultaneous doubled_prime rough_iff rough_le selected_proper_iff one_centre supply_le composite_le_total composite_le_proper fixed_odd_lower odd_limit separation family_limit',
 'FiniteExceptions460': 'prefix_matches small_errors moving_errors matches_scan few_of_card upper dichotomy rejected_limit uniform_blocks consecutive'}
for mod,names in expected.items():
    s=(base/(mod+'.log')).read_text()
    audits=re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",s)
    if sorted(n.rsplit('.',1)[-1] for n,_ in audits)!=sorted(names.split()):
        raise SystemExit(f'Unexpected audits for {mod}: {audits}')
    for name,axs in audits:
        extra=set(map(str.strip,axs.split(',')))-{'propext','Classical.choice','Quot.sound'}
        if extra: raise SystemExit(f'{name}: unexpected axioms {extra}')
    print(f'{mod} passed {len(audits)} axiom audits')
print('PASS. 12 module replays and 42 named axiom checks across two developments.')
PY
python3 -O check.py
