#!/usr/bin/env bash
set -euo pipefail
for mod in AcquisitionFixedPoint ForcedDescent Threshold Hybrid Mixed Supply Wheel Controls PrimeTail Blind Ceiling; do
  if grep -En '\b(sorry|admit|native_decide|sorryAx)\b|^[[:space:]]*(axiom|constant)[[:space:]]' "$mod.lean"; then exit 1; fi
  lean -j2 -DwarningAsError=true -o "$mod.olean" "$mod.lean"
  leanchecker --verbose "$mod"
done
lean -j2 -DwarningAsError=true Audit460.lean | tee audit.log
python3 validate.py audit.log
python3 cert.py
python3 mixed_test.py
