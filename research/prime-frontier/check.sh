#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
lake build Finite
lake env lean -DwarningAsError=true research/prime-frontier/PrimeFrontier.lean | tee /tmp/erdos460-prime-frontier-audit.log
python3 - <<'PY'
from pathlib import Path
import re

source = Path('research/prime-frontier/PrimeFrontier.lean').read_text()
if re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b', source):
    raise SystemExit('Forbidden proof escape in PrimeFrontier.lean')

expected = {'Erdos460.' + s for s in (
    'first_uncovered_prime_rough',
    'first_uncovered_prime_selected',
    'first_uncovered_prime_frontier',
    'initial_zero_prefix_iff_prime_cover',
    'thirty_first_uncovered_prime')}
log = Path('/tmp/erdos460-prime-frontier-audit.log').read_text()
rows = re.findall(
    r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*$",
    log, re.M)
actual = {name for name, _ in rows}
if actual != expected or len(rows) != len(expected):
    raise SystemExit(f'Axiom report mismatch: expected {expected}, got {rows}')
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
for name, row in rows:
    got = {t.strip() for t in row.split(',') if t.strip()}
    if got - allowed:
        raise SystemExit(f'{name}: unapproved axioms {got - allowed}')
print(f'AXIOM_AUDIT_PASS: {len(rows)} theorems, standard axioms only')
PY
python3 research/prime-frontier/check_prime_frontier.py
python3 -O research/prime-frontier/check_prime_frontier.py
echo PRIME_FRONTIER_EXIT=0
