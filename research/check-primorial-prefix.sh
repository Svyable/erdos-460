#!/usr/bin/env bash
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
cp "$root/research/AcquisitionFixedPoint.lean" "$work/"
cp "$root/research/PrimorialPrefix.lean" "$work/"
cd "$work"
export LEAN_PATH="$work"
lean -DwarningAsError=true -o AcquisitionFixedPoint.olean AcquisitionFixedPoint.lean > parent.log
lean -DwarningAsError=true -o PrimorialPrefix.olean PrimorialPrefix.lean > primorial.log
leanchecker AcquisitionFixedPoint
leanchecker PrimorialPrefix
python3 - primorial.log PrimorialPrefix.lean <<'PY'
import pathlib, re, sys
log = pathlib.Path(sys.argv[1]).read_text()
source = pathlib.Path(sys.argv[2]).read_text()
rows = re.findall(r"'Erdos460\.PrimorialPrefix\.(\w+)' depends on axioms: \[([^\]]*)\]", log)
expected = {
    "anchored_prefix_iff", "bareSelected_greedy", "prime_offset_no_collision",
    "bare_prime_selected", "bare_composite_rejected", "bare_prefix_iff",
    "actual_anchored_prefix", "actual_bare_prefix", "wheelFactorial_pos",
    "dvd_wheelFactorial", "wheelFactorial_large", "cofinal_anchored_gap",
    "wheel_210", "anchored_210", "bare_210"
}
names = [x for x, _ in rows]
if len(names) != len(expected) or set(names) != expected:
    raise SystemExit(f"AXIOM_AUDIT_MISSING: {set(names)^expected}")
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, contents in rows:
    axioms = set(contents.split(", ")) if contents else set()
    if not axioms <= allowed:
        raise SystemExit(f"UNEXPECTED_AXIOMS: {name} {axioms-allowed}")
if re.search(r"\b(sorry|admit|axiom|native_decide)\b", source):
    raise SystemExit("PROOF_ESCAPE_DETECTED")
print(f"PASS {len(rows)} standard-only exact Lean axiom audits")
PY
python3 "$root/research/check_primorial_prefix.py"
python3 -O "$root/research/check_primorial_prefix.py"
