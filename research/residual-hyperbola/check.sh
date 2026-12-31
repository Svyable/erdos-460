#!/usr/bin/env bash
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
test "$(cat lean-toolchain)" = leanprover/lean4:v4.36.0
test "$(git hash-object research/AcquisitionFixedPoint.lean)" = 8f72fe48981c6466fd41659726ad9fea33f56ea1
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
lean --version
if grep -En '(^|[^A-Za-z0-9_])(sorry|admit|axiom|native_decide)([^A-Za-z0-9_]|$)' research/residual-hyperbola/ResidualHyperbola.lean research/residual-hyperbola/ResidualCompression.lean; then
  echo 'Unexpected proof escape'; exit 1
fi
lean -DwarningAsError=true -o "$tmp/AcquisitionFixedPoint.olean" research/AcquisitionFixedPoint.lean > "$tmp/parent.log"
LEAN_PATH="$tmp" lean -DwarningAsError=true -o "$tmp/ResidualHyperbola.olean" research/residual-hyperbola/ResidualHyperbola.lean | tee "$tmp/axioms.log"
LEAN_PATH="$tmp" lean -DwarningAsError=true -o "$tmp/ResidualCompression.olean" research/residual-hyperbola/ResidualCompression.lean | tee -a "$tmp/axioms.log"
python3 - "$tmp/axioms.log" <<'PY'
import re,sys
from pathlib import Path
prefix="Erdos460.ResidualHyperbola."
expected={prefix+x for x in ["carrier_iff","of_actual_hit","row_rejected","owner_incidence","row_interval","rough_jump","inversion_height","descending_of_height","descending_of_square_height","equal_residual_gap","target_unique","residual_ceiling","ordered_residuals","rough_rank_lower","heavy_label_height","forced_unit_residual","high_band_no_pair","carrier_boundary","height_hypothesis_needed","distinct_residual_control"]}
expected |= {"Erdos460.ResidualCompression."+x for x in ["residue_gap","equal_residue_forbidden","tier_key_lt","tier_key_ne","nodup_subset_length","two_tier_capacity","actual_two_tier_capacity","unit_tier_retirement"]}
text=Path(sys.argv[1]).read_text()
seen=set()
for line in text.splitlines():
    m=re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",line.strip())
    if not m:
        continue
    name, deps=m.groups()
    if name not in expected or name in seen:
        raise SystemExit("unexpected or repeated report: "+line)
    seen.add(name)
    if not {v.strip() for v in (deps or "").split(",") if v.strip()} <= {"propext","Classical.choice","Quot.sound"}:
        raise SystemExit("unexpected dependency: "+line)
if seen != expected:
    raise SystemExit("missing declarations: "+str(expected-seen))
print("PASS",len(seen),"exact named axiom reports")
PY
python3 research/residual-hyperbola/replay.py
python3 -O research/residual-hyperbola/replay.py
python3 research/residual-hyperbola/replay_compression.py
python3 -O research/residual-hyperbola/replay_compression.py
echo RESIDUAL_HYPERBOLA_EXIT=0
