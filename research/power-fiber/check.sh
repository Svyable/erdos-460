#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
root="$PWD"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
pin=$(cat lean-toolchain)
version=$(elan run "$pin" lean --version)
echo "$version"
[[ "$version" == "Lean (version ${pin##*:v},"* ]]
# The optional cache checkout must use the identical manifest and pin.
lake_root=${ERDOS460_LAKE_ROOT:-$root}
cmp "$root/lean-toolchain" "$lake_root/lean-toolchain"
cmp "$root/lake-manifest.json" "$lake_root/lake-manifest.json"
python3 - "$lake_root" <<'PY'
import json,subprocess,sys
from pathlib import Path
r=Path(sys.argv[1]); m=json.loads((r/'lake-manifest.json').read_text())
pin=next(x['rev'] for x in m['packages'] if x['name']=='mathlib')
actual=subprocess.check_output(['git','-C',str(r/'.lake/packages/mathlib'),'rev-parse','HEAD'],text=True).strip()
if actual!=pin: raise SystemExit(f'Mathlib pin mismatch {actual} != {pin}')
print('Mathlib revision:',actual)
PY
LP=$(cd "$lake_root" && lake env printenv LEAN_PATH)
lean_cmd=(elan run "$pin" lean -DwarningAsError=true)
LEAN_PATH="$work:$LP" "${lean_cmd[@]}" -o "$work/AcquisitionFixedPoint.olean" research/AcquisitionFixedPoint.lean > "$work/base.log"
LEAN_PATH="$work:$LP" "${lean_cmd[@]}" -o "$work/WheelShadow.olean" research/wheel-shadow/WheelShadow.lean > "$work/wheel.log"
LEAN_PATH="$work:$LP" "${lean_cmd[@]}" -o "$work/OffsetEuler.olean" research/offset-euler/OffsetEuler.lean | tee "$work/euler.log"
LEAN_PATH="$work:$LP" "${lean_cmd[@]}" -o "$work/PolynomialWindow.olean" research/offset-euler/PolynomialWindow.lean | tee "$work/poly.log"
LEAN_PATH="$work:$LP" "${lean_cmd[@]}" -o "$work/PowerFiber.olean" research/power-fiber/PowerFiber.lean | tee "$work/fiber.log"
python3 - "$work" <<'PY'
import re, sys
from pathlib import Path
w=Path(sys.argv[1]); allow={'propext','Classical.choice','Quot.sound'}
for path in w.glob('*.log'):
    s=path.read_text()
    if 'sorryAx' in s: raise SystemExit(f'admission in {path}')
    for row in re.findall(r'depends on axioms: \[([^\]]*)\]',s):
        if not {x.strip() for x in row.split(',') if x.strip()}<=allow: raise SystemExit(f'custom axiom: {row}')
expected={
'euler': {'cost_eq_cast','selected_offset_coprime','factored_mass_le_product','prefix_factored','prefix_le_anchor_product','prefix_tail_eq','factor_ge_one','mask_allowed_subset','mask_prefix_product','locked_prefix_product','mask_cost_tail_bound','locked_cost_tail_bound','tail_le_cost','locked_cofinal_iff','locked_cofinal_refutes_divergence'},
'poly': {'div_le_factorial_valuation','half_quotient','prime_window_harmonic','log_factor_le','window_product_bound','polynomial_product_bound','polynomial_residual_iff','polynomial_residual_refutes_divergence'}}
for name, want in expected.items():
    s=(w/(name+'.log')).read_text()
    got=set(re.findall(r"'Erdos460\.Acquisition\.OffsetEuler\.(\w+)' (?:depends on axioms|does not depend on any axioms)",s))
    if got!=want: raise SystemExit(f'audit mismatch {name}: {got ^ want}')
    print(name,len(want),'named audits; standard axioms only')
f= w/'fiber.log'
got=set(re.findall(r"'Erdos460\.Acquisition\.PowerFiber\.(\w+)' (?:depends on axioms|does not depend on any axioms)",f.read_text()))
want={'core_factor','core_pos','core_not_three','same_core_ratio','power_mass_bound','fiber_nonempty','first_mem','first_le','frontier_subset','first_injective','frontier_mass_bounds','locked_core_rough','residual_frontier_bounds','cofinal_frontier_iff','polynomial_frontier_iff','polynomial_frontier_refutes_divergence'}
if got!=want: raise SystemExit(f'fiber audit mismatch: {got ^ want}')
print('fiber',len(want),'named audits; standard axioms only')
for source in list(Path('research/offset-euler').glob('*.lean'))+list(Path('research/power-fiber').glob('*.lean')):
    if re.search(r'\b(?:sorry|admit)\b|^\s*axiom\b',source.read_text(),re.M): raise SystemExit('admission or custom axiom in '+str(source))
PY
python3 research/offset-euler/replay.py
python3 -O research/offset-euler/replay.py
python3 research/power-fiber/replay.py
python3 -O research/power-fiber/replay.py
