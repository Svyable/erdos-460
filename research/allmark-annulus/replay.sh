#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
cp "$here/Annulus.lean" "$here/../upper-transport/Transport.lean" \
   "$here/../AcquisitionFixedPoint.lean" "$tmp/"
(
  cd "$tmp"
  export LEAN_PATH="$tmp"
  lean -DwarningAsError=true -o Transport.olean Transport.lean > transport.log
  lean -DwarningAsError=true -o AcquisitionFixedPoint.olean AcquisitionFixedPoint.lean > acquisition.log
  lean -DwarningAsError=true -o Annulus.olean Annulus.lean | tee axioms.log
  leanchecker Annulus
)
python3 - "$tmp/axioms.log" <<'PY'
import re,sys
names={"farList_mem","farList_bill","exact_annulus_sandwich",
       "far_least","far_label_unique","scaled_far_charge","far_prime_bill",
       "allmark_far_bounds","least_exists","least_prime","near_iff_least",
       "near_row","row_injective","selection_disagreement",
       "allmark_weight_bounds","rectangle_budget_impossible"}
found={}
for name, group in re.findall(r"'Erdos460AllMarkAnnulus\.(\w+)' depends on axioms: \[([^\]]*)\]",open(sys.argv[1]).read()):
    if name in found:
        raise SystemExit("duplicate audit "+name)
    found[name]=set(x.strip() for x in group.split(",") if x.strip())
if set(found)!=names or any(v-{"propext","Classical.choice","Quot.sound"} for v in found.values()):
    raise SystemExit("axiom audit failed: "+repr(found))
print("PASS sixteen named standard-axiom audits")
PY
python3 "$here/check.py" > "$tmp/normal.log"
python3 -O "$here/check.py" > "$tmp/optimized.log"
diff -u "$tmp/normal.log" "$tmp/optimized.log"
cat "$tmp/normal.log"
