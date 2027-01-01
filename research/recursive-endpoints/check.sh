#!/usr/bin/env bash
set -euo pipefail
source_dir="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
cp "$source_dir/RecursiveEndpoint.lean" "$work/"
cd "$work"
lean -DwarningAsError=true -o RecursiveEndpoint.olean RecursiveEndpoint.lean | tee audit.log
LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}" leanchecker RecursiveEndpoint
python3 -I -O - <<'PY'
import re
from pathlib import Path
expected = {
    "holds_split", "gap_split", "Certificate.sound", "no_dvd_between",
    "no_near_centre_on_gap", "two_moduli_gap", "arbitrarily_late_gap",
    "four_slices", "two_moduli_boundary",
}
allowed = {"propext", "Classical.choice", "Quot.sound"}
prefix = "Erdos460.RecursiveEndpoint."
out = Path("audit.log").read_text()
matches = re.findall(r"^'" + re.escape(prefix) + r"([^']+)' (depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$", out, re.M)
if len(matches) != len(expected) or {x[0] for x in matches} != expected:
    raise SystemExit("incomplete or unexpected Lean axiom audit")
for name, _, axes in matches:
    if set(filter(None, map(str.strip, axes.split(",")))) - allowed:
        raise SystemExit(f"nonstandard axiom: {name}: {axes}")
src = Path("RecursiveEndpoint.lean").read_text()
needle = "Holds P lo mid ∧ Holds P mid hi := by"
if src.count(needle) != 1:
    raise SystemExit("seam mutation target is not unique")
Path("BadSeam.lean").write_text(src.replace(needle, "Holds P lo mid ∧ Holds P (mid + 1) hi := by"))
PY
if lean -DwarningAsError=true BadSeam.lean > mutation.log 2>&1; then
  echo "ERROR: dropping the seam was accepted" >&2
  exit 1
fi
grep -q 'BadSeam.lean:.*error:' mutation.log
echo 'RECURSIVE_ENDPOINT_AUDIT_PASS (nine declarations and negative seam control)'
