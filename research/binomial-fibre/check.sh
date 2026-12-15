#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
here="$PWD"
root="$(cd ../.. && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
if [[ -n "${ERDOS460_LEAN_BIN:-}" ]]; then
  L=("$ERDOS460_LEAN_BIN")
else
  L=(lake env lean)
fi
"${L[@]}" --version | grep -F 'version 4.35.0-rc2,'
git rev-parse HEAD
export LEAN_PATH="$tmp:${LEAN_PATH:-}"
for m in AcquisitionFixedPoint SeedRetirement OwnerCuts PrimeTicket LabelMultiplicity; do
  "${L[@]}" -DwarningAsError=true --root="$root" -o "$tmp/$m.olean" "$root/research/$m.lean" > "$tmp/$m.log"
done
"${L[@]}" -DwarningAsError=true "$here/BinomialFibre.lean" | tee "$tmp/audit.log"
python3 - "$tmp/audit.log" <<'PY'
import re,sys
from pathlib import Path
text=Path(sys.argv[1]).read_text()
expected=set('legal_period prime_dvd_block_choose prime_product_dvd fibre_product_dvd_choose fibre_factorial_capacity small_target_cancellation dyadic_period_range assigned_dyadic_factorial_capacity cap_of_factorial_threshold assigned_dyadic_choose_capacity choose_capacity_not_heavy dyadic_retirement_of_choose'.split())
rows=re.findall(r"^'Erdos460\.BinomialFibre\.(\w+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",text,re.M)
if len(rows)!=len(expected) or {x[0] for x in rows}!=expected:
    raise SystemExit(('audit names',rows))
for name,ax in rows:
    if {x.strip() for x in ax.split(',') if x.strip()}-{'propext','Classical.choice','Quot.sound'}:
        raise SystemExit((name,ax))
print('PASS twelve named standard-only audits')
PY
python3 check.py
python3 -O check.py
