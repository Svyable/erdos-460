#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
pin=$(cat lean-toolchain)
elan run "$pin" lean --version
elan run "$pin" lean -DwarningAsError=true -o "$work/AcquisitionFixedPoint.olean" research/AcquisitionFixedPoint.lean > "$work/base.log"
LEAN_PATH="$work${LEAN_PATH:+:$LEAN_PATH}" elan run "$pin" lean -DwarningAsError=true -o "$work/WheelShadow.olean" research/wheel-shadow/WheelShadow.lean | tee "$work/axioms.log"
python3 - "$work/axioms.log" "$work/base.log" <<'PY'
import re, sys
from pathlib import Path
allowed={'propext', 'Classical.choice', 'Quot.sound'}
for f in sys.argv[1:]:
    s=Path(f).read_text()
    for axioms in re.findall(r'depends on axioms: \[([^\]]*)\]',s):
        if not {x.strip() for x in axioms.split(',')} <= allowed:
            raise SystemExit('unexpected axioms: '+axioms)
    if 'sorryAx' in s:
        raise SystemExit('unexpected admission')
s=Path(sys.argv[1]).read_text()
expected={'backward_shadow','wheel_shadow','wheel_shadow_gap','contracted_no_shared_prime','wheel_shadow_separation','wheel_remainder_exclusion','wheel_stride_injection','wheel_stride_prefix','mask_no_early_three','mask_witness_is_anchor','mask_prefix_smooth','threeFreeProduct_spec','locked_endpoint_spec','prime_has_owner','locked_anchor_sweep'}
seen=set(re.findall(r"'Erdos460\.Acquisition\.(\w+)' (?:depends on axioms|does not depend on any axioms)",s))
if seen != expected:
    raise SystemExit(f'audit name mismatch: {seen ^ expected}')
source=Path('research/wheel-shadow/WheelShadow.lean').read_text()
if re.search(r'\b(?:sorry|admit)\b|^\s*axiom\b',source,re.M):
    raise SystemExit('admission or custom axiom in new module')
print('fifteen named audits: standard axioms only')
PY
python3 research/wheel-shadow/replay.py
python3 -O research/wheel-shadow/replay.py
