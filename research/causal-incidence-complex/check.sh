#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

scan_forbidden() {
  local f=$1
  if grep -nE '(^|[^[:alnum:]_])(sorry|admit|native_decide|axiom)([^[:alnum:]_]|$)' "$f"; then
    echo "FAIL: forbidden token in $f" >&2
    exit 1
  fi
}

audit_axioms() {
  local log=$1
  local expect=$2
  python3 - "$log" "$expect" <<'PY'
import re, sys
from pathlib import Path
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
text = Path(sys.argv[1]).read_text()
expect = int(sys.argv[2])
assert 'sorryAx' not in text, text
count = 0
for m in re.finditer(r"depends on axioms: \[([^\]]*)\]", text, re.S):
    count += 1
    axioms = {a.strip() for a in m.group(1).replace('\n', ' ').split(',') if a.strip()}
    assert axioms <= allowed, axioms
count += len(re.findall(r"does not depend on any axioms", text))
assert count == expect, (count, expect, text)
print(text.strip())
print(f'PASS: {count} audited declarations, standard axioms only')
PY
}

scan_forbidden CausalIncidenceComplex.lean
scan_forbidden LemmaL.lean

lean -DwarningAsError=true -o "$tmp/CausalIncidenceComplex.olean" \
  CausalIncidenceComplex.lean > "$tmp/cic.log"
LEAN_PATH="$tmp" lean -DwarningAsError=true -o "$tmp/LemmaL.olean" \
  LemmaL.lean > "$tmp/lemma.log"

audit_axioms "$tmp/cic.log" 6
audit_axioms "$tmp/lemma.log" 24

if command -v leanchecker >/dev/null 2>&1; then
  LEAN_PATH="$tmp" leanchecker -v CausalIncidenceComplex
  LEAN_PATH="$tmp" leanchecker -v LemmaL
  echo 'PASS: leanchecker replay'
else
  echo 'NOTE: leanchecker not on PATH; skipped kernel replay'
fi

python3 replay.py
python3 -O replay.py
