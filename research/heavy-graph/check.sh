#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
L="${LEAN_BIN:-lean}"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
"$L" --version
for m in AcquisitionFixedPoint SeedRetirement OwnerCuts; do
    "$L" -DwarningAsError=true -o "$tmp/$m.olean" "research/$m.lean" > "$tmp/$m.log"
done
"$L" -DwarningAsError=true research/heavy-graph/HeavyGraph.lean | tee "$tmp/audit.log"
python3 - "$tmp/audit.log" <<'PY'
import re,sys
from pathlib import Path
expected=set('affine_residue crt_above graphHit_edge cofactor_iff_gap graph_residues_above prefix_killed rejected_first_hit_late anchor_eligible_of_residue_one realize_heavy_graph crt_height prefix_cost_one first_hit_cofactor_rough'.split())
rows=re.findall(r"^'Erdos460\.HeavyGraph\.(\w+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",Path(sys.argv[1]).read_text(),re.M)
if len(rows)!=len(expected) or {x[0] for x in rows}!=expected:
    raise SystemExit(('audit names',rows))
for name,ax in rows:
    if {x.strip() for x in ax.split(',') if x.strip()}-{'propext','Classical.choice','Quot.sound'}:
        raise SystemExit((name,ax))
print('PASS twelve named standard-only audits')
PY
python3 research/heavy-graph/check.py
python3 -O research/heavy-graph/check.py
