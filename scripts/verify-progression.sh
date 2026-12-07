#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
prefix=$(lean --print-prefix)
for tool in lake leanexport leanchecker nanoda_bin con-ron; do
  test -x "$prefix/bin/$tool" || { echo "missing bundled checker: $tool" >&2; exit 1; }
done
command -v bwrap >/dev/null
config=$(mktemp "${TMPDIR:-/tmp}/progression-comparator.XXXXXX")
trap 'rm -f "$config"' EXIT
python3 - "$config" "$prefix" <<'PY'
import json, pathlib, sys
dest, prefix = sys.argv[1:]
data = json.loads(pathlib.Path("comparator-progression.json").read_text())
assert "external_kernels" not in data
data["external_kernels"] = {
    "nanoda": [f"{prefix}/bin/nanoda_bin"],
    "con-ron": [f"{prefix}/bin/con-ron"],
}
pathlib.Path(dest).write_text(json.dumps(data, indent=2) + "\n")
PY
lake comparator --config "$config"
