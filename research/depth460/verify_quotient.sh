#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH=.
for f in Depth460 Retry460 Quotient460; do
  lean -DwarningAsError=true -o "$f.olean" "$f.lean"
done
leanchecker -v Quotient460
sed 's/2 ∈ scan true 17 2 ∧/2 ∉ scan true 17 2 ∧/' Quotient460.lean > BadQuotient.lean
trap 'rm -f BadQuotient.lean bad-quotient.log' EXIT
if lean -DwarningAsError=true BadQuotient.lean >bad-quotient.log 2>&1; then
    echo "Bad acceptance control passed" >&2; exit 1
fi
grep -q 'Tactic `decide` proved that the proposition' bad-quotient.log
python3 quotient_controls.py
python3 -O quotient_controls.py
