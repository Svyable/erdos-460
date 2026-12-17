#!/usr/bin/env bash
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
cp "$root/research/"{AcquisitionFixedPoint,PrimorialPrefix,OneHoleWheel}.lean "$tmp/"
cd "$tmp"
export LEAN_PATH="$tmp"
for f in AcquisitionFixedPoint PrimorialPrefix OneHoleWheel; do
  lean -DwarningAsError=true -o "$f.olean" "$f.lean" > "$f.log"
  leanchecker "$f"
done
python3 - <<'PY'
import pathlib,re
log = pathlib.Path('OneHoleWheel.log').read_text()
rows = re.findall(r"'Erdos460\.OneHoleWheel\.(\w+)' depends on axioms: \[([^\]]*)\]",log)
expected = {'pure_power','selected_iff_pure','actual_selected_iff_power',
            'skipProduct_pos','skipProduct_coprime','prime_dvd_skipProduct',
            'cofinal_wheel','powers_spaced','prefix_spaced','spaced_mass',
            'prefix_mass_bound','prime_three','cofinal_three_hole'}
if len(rows) != len(expected) or {x for x,_ in rows} != expected:
    raise SystemExit("MISSING OR DUPLICATE AXIOM REPORT")
allowed={'propext','Classical.choice','Quot.sound'}
for name, ax in rows:
    if set(ax.split(', ')) - allowed:
        raise SystemExit(f"Unexpected axiom: {name}: {ax}")
for f in ('OneHoleWheel','PrimorialPrefix','AcquisitionFixedPoint'):
    src=pathlib.Path(f+'.lean').read_text()
    if re.search(r'\b(sorry|admit|native_decide|axiom)\b',src):
        raise SystemExit(f"Unexpected proof escape: {f}")
print("PASS",len(rows),"exact standard-only transitive axiom reports")
PY
python3 "$root/research/check_one_hole_wheel.py"
python3 -O "$root/research/check_one_hole_wheel.py"
