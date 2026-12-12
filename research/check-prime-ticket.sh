#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lean --version | grep -F 'version 4.36.0,'
git rev-parse HEAD
for name in AcquisitionFixedPoint SeedRetirement OwnerCuts PrimeTicket; do
  file="research/$name.lean"
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|native_decide)([^[:alnum:]_]|$)|^[[:space:]]*(axiom|constant)[[:space:]]' "$file"; then exit 1; fi
  lean -DwarningAsError=true -o "$tmp/$name.olean" "$file" > "$tmp/$name.log"
done
cat "$tmp/PrimeTicket.log"
python3 - "$tmp" <<'PY'
import re,sys
from pathlib import Path
names = set('divisor_bits all_multiples transfer_bits ticket_floor distinct_owner_tickets tight_divisor repeated_ticket'.split())
found=[]
for path in Path(sys.argv[1]).glob('*.log'):
    text = path.read_text()
    if 'sorryAx' in text:
        raise SystemExit('unexpected dependency')
    for name, axioms in re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",text,re.M):
        if not {x.strip() for x in axioms.split(',') if x.strip()} <= {'propext','Quot.sound','Classical.choice'}:
            raise SystemExit((name,axioms))
        if name.startswith('Erdos460.PrimeTicket.'):
            found.append(name.split('.')[-1])
if len(found)!=len(names) or set(found)!=names:
    raise SystemExit(('bad audit',found))
print('PASS seven named PrimeTicket audits')
PY
python3 research/check_prime_ticket.py
python3 -O research/check_prime_ticket.py
