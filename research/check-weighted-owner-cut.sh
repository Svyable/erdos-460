#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
build_dir=$(mktemp -d)
trap 'rm -rf "$build_dir"' EXIT
toolchain=leanprover/lean4:v4.36.0
if [[ -n "${OWNER_CUT_LEAN_BIN:-}" ]]; then
  lean_cmd=("$OWNER_CUT_LEAN_BIN")
else
  lean_cmd=(lean +"$toolchain")
fi
owner_cut_version=$("${lean_cmd[@]}" --version)
echo "$owner_cut_version"
[[ "$owner_cut_version" == "Lean (version 4.36.0,"* ]]
git rev-parse HEAD
python3 - <<'PY'
import re
from pathlib import Path
for name in ("AcquisitionFixedPoint.lean","SeedRetirement.lean","WeightedOwnerCut.lean"):
    s=Path("research",name).read_text()
    s=re.sub(r"/\-.*?\-/","",s,flags=re.S)
    s=re.sub(r"--[^\n]*","",s)
    if re.search(r"\b(sorry|admit|native_decide)\b|^\s*(axiom|constant)\s",s,re.M):
        raise SystemExit("proof escape: "+name)
PY
"${lean_cmd[@]}" -DwarningAsError=true -o "$build_dir/AcquisitionFixedPoint.olean" research/AcquisitionFixedPoint.lean > "$build_dir/parent.log"
LEAN_PATH="$build_dir" "${lean_cmd[@]}" -DwarningAsError=true -o "$build_dir/SeedRetirement.olean" research/SeedRetirement.lean > "$build_dir/seed.log"
LEAN_PATH="$build_dir" "${lean_cmd[@]}" -DwarningAsError=true -o "$build_dir/WeightedOwnerCut.olean" research/WeightedOwnerCut.lean | tee "$build_dir/core.log"
python3 - "$build_dir/core.log" "$build_dir/seed.log" "$build_dir/parent.log" <<'PY'
import re,sys
from pathlib import Path
expected=set("""load_conservation cut_excess_lower_bound row_has_positive_blocker blocker_owner_is_selected exists_legal_assignment actual_owner_cut actual_owner_strict_cut weighted_reuse_control incomplete_cut_control""".split())
allowed={"propext","Classical.choice","Quot.sound"}
found=set()
for path in sys.argv[1:]:
    for name,axs in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",Path(path).read_text()):
        if not {a.strip() for a in axs.split(",") if a.strip()} <= allowed:
            raise SystemExit((name,axs))
        if name.startswith("Erdos460.WeightedOwnerCut."): found.add(name.split(".")[-1])
    for name in re.findall(r"'([^']+)' does not depend on any axioms",Path(path).read_text()):
        if name.startswith("Erdos460.WeightedOwnerCut."): found.add(name.split(".")[-1])
if found != expected: raise SystemExit(("named audit mismatch",expected-found,found-expected))
print("9 exact weighted-cut axiom audits PASS; standard axioms only")
PY
python3 research/check_weighted_owner_cut.py
python3 -O research/check_weighted_owner_cut.py
