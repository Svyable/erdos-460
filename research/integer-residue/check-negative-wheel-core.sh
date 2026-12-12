#!/usr/bin/env bash
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
negative_tmp=$(mktemp -d)
trap 'rm -rf "$negative_tmp"' EXIT
negative_bin="$(python3 -c 'import os; print(os.getenv("LEANBIN", "lean"))')"
negative_old_path="$(python3 -c 'import os; print(os.getenv("LEAN_PATH", ""))')"
export LEAN_PATH="$negative_tmp:$negative_old_path"
"$negative_bin" --version
git rev-parse HEAD
python3 - <<'PY'
import re
from pathlib import Path
for name in ("research/AcquisitionFixedPoint.lean",
             "research/integer-residue/IntegerResidue.lean",
             "research/integer-residue/AnchorPerturbation.lean",
             "research/integer-residue/NegativeWheel.lean"):
    text = Path(name).read_text()
    if re.search(r"\b(sorry|admit|native_decide)\b|^\s*(axiom|constant)\s", text, re.M):
        raise SystemExit("disallowed proof token: " + name)
print("negative wheel source guard PASS")
PY
"$negative_bin" -DwarningAsError=true -o "$negative_tmp/AcquisitionFixedPoint.olean" research/AcquisitionFixedPoint.lean > "$negative_tmp/parent.log"
for module in IntegerResidue AnchorPerturbation NegativeWheel; do
    "$negative_bin" -DwarningAsError=true -o "$negative_tmp/$module.olean" "research/integer-residue/$module.lean" | tee -a "$negative_tmp/audit.log"
done
python3 - "$negative_tmp/audit.log" <<'PY'
import re
import sys
text = open(sys.argv[1]).read()
prefix = "Erdos460.NegativeWheel."
expected = {prefix+x for x in (
    "restricted_unique_prime_owner", "restricted_prime_owner", "prime_owner",
    "factor_injective", "canonical_owner", "canonical_owner_injective", "unit_wheel_owner")}
found = set()
for name, axioms in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", text):
    actual = {a.strip() for a in axioms.split(",") if a.strip()}
    if not actual <= {"propext", "Classical.choice", "Quot.sound"}:
        raise SystemExit((name, actual))
    if name.startswith(prefix):
        found.add(name)
for name in re.findall(r"'([^']+)' does not depend on any axioms", text):
    if name.startswith(prefix):
        found.add(name)
if found != expected:
    raise SystemExit(("missing/extra audits", expected-found, found-expected))
print("7 exact named negative-wheel axiom audits PASS")
PY
python3 research/integer-residue/replay_negative_wheel.py
python3 -O research/integer-residue/replay_negative_wheel.py
echo NEGATIVE_WHEEL_CORE_EXIT=0
