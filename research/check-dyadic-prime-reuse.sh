#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
build_root=$(mktemp -d)
trap 'rm -rf "$build_root"' EXIT
lean --version | grep -F 'version 4.36.0,'
git rev-parse HEAD
for pass in first second; do
  mkdir "$build_root/$pass"
  export LEAN_PATH="$build_root/$pass"
  for module in AcquisitionFixedPoint SeedRetirement OwnerCuts PrimeTicket DyadicPrimeReuse; do
    source_file="research/$module.lean"
    if grep -En '(^|[^[:alnum:]_])(sorry|admit|native_decide)([^[:alnum:]_]|$)|^[[:space:]]*(axiom|constant)[[:space:]]' "$source_file"; then exit 1; fi
    lean -j1 -M2048 -DwarningAsError=true -o "$LEAN_PATH/$module.olean" "$source_file" > "$LEAN_PATH/$module.log"
  done
done
diff -u "$build_root/first/DyadicPrimeReuse.log" "$build_root/second/DyadicPrimeReuse.log"
cat "$build_root/first/DyadicPrimeReuse.log"
python3 - "$build_root/first" <<'PY'
import re,sys
from pathlib import Path
expected = {'Erdos460.DyadicPrimeReuse.' + name for name in (
    'dyadic_tail', 'bucket_weight', 'cutoff_bits', 'prime_bucket_cost',
    'bounded_prime_buckets', 'bucket_partition', 'assignment_mass_exact',
    'bounded_assignment_buckets', 'heavy_partition', 'heavy_concentration',
    'assignment_heavy_concentration',
    'assigned_bucket_targets_nodup')}
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
found = []
for path in Path(sys.argv[1]).glob('*.log'):
    text = path.read_text()
    if 'sorryAx' in text:
        raise RuntimeError(('admitted dependency', str(path)))
    for name, axioms in re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$", text, re.M):
        if set(filter(None, (a.strip() for a in axioms.split(',')))) - allowed:
            raise RuntimeError(('nonstandard axioms', name, axioms))
        if name.startswith('Erdos460.DyadicPrimeReuse.'):
            found.append(name)
if len(found) != len(expected) or set(found) != expected:
    raise RuntimeError(('missing or unexpected new audits', found))
print('PASS', len(expected), 'named DyadicPrimeReuse declarations; standard axioms only')
PY
sha256sum research/DyadicPrimeReuse.lean
python3 research/check_dyadic_prime_reuse.py
python3 -O research/check_dyadic_prime_reuse.py
