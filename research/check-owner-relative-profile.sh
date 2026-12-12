#!/usr/bin/env bash
set -euo pipefail
relative_dir=$(cd "$(dirname "$0")" && pwd)
relative_tmp=$(mktemp -d)
trap 'rm -rf "$relative_tmp"' EXIT
relative_evidence="$relative_dir/owner-relative-evidence"
mkdir -p "$relative_evidence"
if [[ -n "${OWNER_RELATIVE_LEAN:-}" ]]; then
  relative_lean=("$OWNER_RELATIVE_LEAN")
  relative_checker="$(dirname "$OWNER_RELATIVE_LEAN")/leanchecker"
else
  relative_lean=(lean +leanprover/lean4:v4.36.0)
  relative_checker="$(dirname "$(elan which lean)")/leanchecker"
fi
"${relative_lean[@]}" --version | tee "$relative_evidence/version.log"
python3 - "$relative_evidence/version.log" <<'PY'
from pathlib import Path
import sys
if 'version 4.36.0,' not in Path(sys.argv[1]).read_text():
    raise SystemExit('unexpected Lean version')
PY
git -C "$relative_dir" rev-parse HEAD 2>/dev/null || echo 'Standalone exact-source replay'
python3 - "$relative_dir" <<'PY'
import hashlib, re, sys
from pathlib import Path
root = Path(sys.argv[1])
for name in ('AcquisitionFixedPoint', 'SeedRetirement', 'OwnerProfile', 'OwnerRelativeProfile'):
    data = (root / (name + '.lean')).read_bytes()
    if re.search(r'\b(sorry|admit|native_decide)\b|^\s*(axiom|constant)\s', data.decode(), re.M):
        raise SystemExit(('disallowed proof token', name))
    print(name, hashlib.sha256(data).hexdigest())
PY
for relative_module in AcquisitionFixedPoint SeedRetirement OwnerProfile OwnerRelativeProfile; do
  LEAN_PATH="$relative_tmp" "${relative_lean[@]}" -j1 -DwarningAsError=true \
    -o "$relative_tmp/$relative_module.olean" "$relative_dir/$relative_module.lean" \
    | tee "$relative_evidence/$relative_module.log"
done
python3 - "$relative_evidence" <<'PY'
from pathlib import Path
import re, sys
root = Path(sys.argv[1])
expected = set('relative_determinant_ne relative_common_modulus_lt bucket_lt common_distance_dvd_gap bucket_overlap_dvd_gap bucket_pair_gcd_le_gap large_label_unique_bucket mixed_slot_bucket_dvd mixed_owner_product_dvd mixed_owner_product_le mixed_owner_power_le mixed_slot_463_control acquired_target_zero_control zero_cofactor_control repeated_label_control small_label_overlap_control'.split())
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
found = []
pattern = re.compile(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)")
for module in ('AcquisitionFixedPoint', 'SeedRetirement', 'OwnerProfile', 'OwnerRelativeProfile'):
    matches = list(pattern.finditer((root / (module + '.log')).read_text()))
    if not matches:
        raise SystemExit(('missing axiom output', module))
    for match in matches:
        name, axioms = match.groups()
        actual = {a.strip() for a in (axioms or '').split(',') if a.strip()}
        if not actual <= allowed:
            raise SystemExit(('nonstandard axioms', name, actual))
        if name.startswith('Erdos460.OwnerRelativeProfile.'):
            found.append(name.rsplit('.', 1)[1])
if len(found) != len(expected) or set(found) != expected:
    raise SystemExit(('wrong named audits', found, expected - set(found)))
print('16 exact named relative-profile audits PASS; imported reports standard only')
PY
PATH="$(dirname "$relative_checker"):$PATH" LEAN_PATH="$relative_tmp" \
  "$relative_checker" -v OwnerRelativeProfile | tee "$relative_evidence/kernel.log"
python3 "$relative_dir/check_owner_relative_profile.py" | tee "$relative_evidence/python.log"
python3 -O "$relative_dir/check_owner_relative_profile.py" | tee "$relative_evidence/python-optimized.log"
echo OWNER_RELATIVE_PROFILE_EXIT=0
