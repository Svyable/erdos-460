#!/usr/bin/env bash
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp research/AcquisitionFixedPoint.lean research/locked-near/ExactLock.lean "$tmp/"
(
 cd "$tmp"
 export LEAN_PATH=.
 lean -DwarningAsError=true -o AcquisitionFixedPoint.olean AcquisitionFixedPoint.lean
 lean -DwarningAsError=true ExactLock.lean | tee audit.log
 python3 - <<'PY'
import re
s=open('audit.log').read()
for name in ['one_selected','exact_prefix','actual_target','near_height']:
    full='Erdos460.Acquisition.LockedWheel.'+name
    m=re.search(re.escape("'"+full+"'")+r" depends on axioms:\s*\[([^\]]*)\]",s)
    if m is None:
        if "'"+full+"' does not depend on any axioms" not in s:
            raise SystemExit('missing '+full)
        axioms=set()
    else:
        axioms={a.strip() for a in m.group(1).split(',') if a.strip()}
    if not axioms <= {'propext','Classical.choice','Quot.sound'}:
        raise SystemExit(str((full,axioms)))
    print(full, sorted(axioms))
PY
 ! grep -nE '\b(sorry|admit|native_decide)\b' ExactLock.lean
)
python3 research/locked-near/replay.py
python3 -O research/locked-near/replay.py
