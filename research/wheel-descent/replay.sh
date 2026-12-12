#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
cp "$here/WheelDescent.lean" "$here/../shift-tail/ShiftTail.lean" \
   "$here/../AcquisitionFixedPoint.lean" "$tmp/"
(
  cd "$tmp"
  export LEAN_PATH="$tmp"
  lean -DwarningAsError=true -o AcquisitionFixedPoint.olean AcquisitionFixedPoint.lean > acquisition.log
  lean -DwarningAsError=true -o ShiftTail.olean ShiftTail.lean > shift.log
  lean -DwarningAsError=true -o WheelDescent.olean WheelDescent.lean | tee axioms.log
  leanchecker WheelDescent
)
python3 - "$tmp/axioms.log" <<'PY'
import re,sys
names={"shift_divisibility","prefix_pair","prefix_copy","after_center",
       "small_prime_blocked","positive_wheel_prefix","prefix_support_eq",
       "harmonic_sublist","wheel_cost_descent","divergence_iff_hard",
       "bounded_iff_hard_bounded"}
found={}
for name, group in re.findall(r"'Erdos460\.Acquisition\.WheelDescent\.(\w+)' depends on axioms: \[([^\]]*)\]",open(sys.argv[1]).read()):
    if name in found:
        raise SystemExit("duplicate audit "+name)
    found[name]=set(x.strip() for x in group.split(",") if x.strip())
if set(found)!=names or any(v-{"propext","Classical.choice","Quot.sound"} for v in found.values()):
    raise SystemExit("axiom audit failed: "+repr(found))
print("PASS eleven named standard-axiom audits")
PY
python3 "$here/check.py" > "$tmp/normal.log"
python3 -O "$here/check.py" > "$tmp/optimized.log"
diff -u "$tmp/normal.log" "$tmp/optimized.log"
cat "$tmp/normal.log"
