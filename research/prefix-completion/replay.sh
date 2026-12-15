#!/usr/bin/env bash
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
test "$(git hash-object research/AcquisitionFixedPoint.lean)" = 8f72fe48981c6466fd41659726ad9fea33f56ea1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp lean-toolchain research/AcquisitionFixedPoint.lean research/prefix-completion/PrefixCompletion.lean "$work/"
(
  cd "$work"
  export LEAN_PATH=.
  lean -DwarningAsError=true -o AcquisitionFixedPoint.olean AcquisitionFixedPoint.lean > parent.log
  lean -DwarningAsError=true -DautoImplicit=false PrefixCompletion.lean | tee proof.log
  python3 - <<'PY'
import re
from pathlib import Path
src=Path('PrefixCompletion.lean').read_text()
assert not re.search(r'\b(sorry|admit|native_decide|axiom)\b',src)
log=Path('proof.log').read_text()
rows=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",log,re.S)
expected={'prefix_agreement','complete_pairwise','complete_saturation','complete_maximal','wheel_prefix','forced_composite_disagreement','complete_cost_bound','wheel_prefix_cost','wheel_completion_bound'}
assert len(rows)==len(expected)
assert {name.rsplit('.',1)[-1] for name,_ in rows}==expected
for name,row in rows:
    assert {x.strip() for x in row.split(',') if x.strip()} <= {'propext','Classical.choice','Quot.sound'},name
print('9 named Lean axiom checks passed')
PY
)
python3 research/prefix-completion/check.py
python3 -O research/prefix-completion/check.py
