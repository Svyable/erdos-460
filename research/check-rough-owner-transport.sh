#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
toolchain=leanprover/lean4:v4.36.0
if command -v elan >/dev/null 2>&1; then
  lean_cmd=(lean +"$toolchain")
else
  lean_cmd=(lean)
fi
version=$("${lean_cmd[@]}" --version)
printf '%s\n' "$version"
if ! grep -Eq 'version 4\.36\.0([, )]|$)' <<< "$version"; then exit 1; fi
git rev-parse HEAD
for src in research/AcquisitionFixedPoint.lean research/SeedRetirement.lean research/RoughOwnerTransport.lean; do
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|native_decide)([^[:alnum:]_]|$)|^[[:space:]]*(axiom|constant)[[:space:]]' "$src"; then
    exit 1
  fi
  sha256sum "$src"
done
"${lean_cmd[@]}" -DwarningAsError=true -o "$tmp/AcquisitionFixedPoint.olean" research/AcquisitionFixedPoint.lean > "$tmp/acquisition.log"
LEAN_PATH="$tmp" "${lean_cmd[@]}" -DwarningAsError=true -o "$tmp/SeedRetirement.olean" research/SeedRetirement.lean > "$tmp/seed.log"
LEAN_PATH="$tmp" "${lean_cmd[@]}" -DwarningAsError=true -o "$tmp/RoughOwnerTransport.olean" research/RoughOwnerTransport.lean | tee "$tmp/transport.log"
python3 - "$tmp/transport.log" "$tmp/acquisition.log" "$tmp/seed.log" <<'PY'
import re,sys
from pathlib import Path
names=set("rough_of_dvd rough_prime_mul quotient_coordinates actual_row_transport mem_roughIndices actual_rough_offset_card roughIndices_mono actual_weighted_rough_capacity full_interval_positive block_interval_long shared_row_control strict_self_boundary rat_weighted_card_cap actual_rat_weighted_rough_suffix_capacity actual_rat_weighted_rough_capacity".split())
allowed={"propext","Classical.choice","Quot.sound"}
prefix="Erdos460.RoughOwnerTransport."
def reports(log):
    rows=re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",log)
    rows += [(n,"") for n in re.findall(r"'([^']+)' does not depend on any axioms",log)]
    return rows
def check_target(log):
    found=[]
    for name, ax in reports(log):
        actual={s.strip() for s in ax.split(",") if s.strip()}
        if not actual<=allowed: raise ValueError((name,actual))
        if name.startswith(prefix): found.append(name[len(prefix):])
    if len(found)!=len(names) or set(found)!=names:
        raise ValueError(("missing/duplicate/extra audits",names-set(found),found))
check_target(Path(sys.argv[1]).read_text())
for path in sys.argv[2:]:
    rows=reports(Path(path).read_text())
    if not rows: raise ValueError(("empty parent audit",path))
    for name, ax in rows:
        actual={s.strip() for s in ax.split(",") if s.strip()}
        if not actual<=allowed: raise ValueError((name,actual))
valid="\n".join(f"'{prefix}{n}' depends on axioms: [propext]" for n in sorted(names))
check_target(valid)
bad=[valid.replace("[propext]","[sorryAx]",1),valid.split("\n",1)[1],
     valid+"\n"+valid.split("\n",1)[0],valid.replace("[propext]","[customAxiom]",1)]
for control in bad:
    try: check_target(control)
    except ValueError: pass
    else: raise ValueError("negative audit control accepted")
print("15 exact named standard-only axiom audits and 4 rejection controls PASS")
PY
prefix=$("${lean_cmd[@]}" --print-prefix)
LEAN_PATH="$tmp" "$prefix/bin/leanchecker" --fresh RoughOwnerTransport
python3 research/check_rough_owner_transport.py
python3 -O research/check_rough_owner_transport.py
echo "ROUGH_OWNER_TRANSPORT_EXIT=0"

