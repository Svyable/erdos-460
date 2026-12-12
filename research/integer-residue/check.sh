#!/usr/bin/env bash
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
bin=${LEANBIN:-lean}
export LEAN_PATH="$tmp${LEAN_PATH:+:$LEAN_PATH}"
"$bin" --version
"$bin" -DwarningAsError=true -o "$tmp/AcquisitionFixedPoint.olean" research/AcquisitionFixedPoint.lean > "$tmp/parent.log"
modules=(IntegerResidue AnchorPerturbation IntegerResidueDivergence AnchorRootWeight WheelResidue)
if [[ ${1:-} == --core ]]; then
    modules=(IntegerResidue AnchorPerturbation)
fi
for m in "${modules[@]}"; do
    "$bin" -DwarningAsError=true -o "$tmp/$m.olean" "research/integer-residue/$m.lean" | tee -a "$tmp/audit.log"
done
python3 - "$tmp/audit.log" "${1:-}" <<'PY'
import re,sys
s=open(sys.argv[1]).read()
rows=re.findall(r"depends on axioms: \[([^\]]*)\]",s)
expected=9 if sys.argv[2]=="--core" else 26
if len(rows)+s.count("does not depend on any axioms") != expected:
    raise AssertionError(s)
for row in rows:
    if not {x.strip() for x in row.split(",")} <= {"propext","Classical.choice","Quot.sound"}:
        raise AssertionError(row)
print(f"{expected} named audits; only standard axioms")
PY
