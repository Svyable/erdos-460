#!/usr/bin/env bash
set -euo pipefail
lean --version
git rev-parse HEAD
build_dir="$(mktemp -d)"
trap 'rm -rf "$build_dir"' EXIT
cp research/AcquisitionFixedPoint.lean "$build_dir/AcquisitionFixedPoint.lean"
cp research/causal-cover/FractionalCover.lean "$build_dir/FractionalCover.lean"
export LEAN_PATH="$build_dir"
lean -j 2 -DwarningAsError=true -o "$build_dir/AcquisitionFixedPoint.olean" "$build_dir/AcquisitionFixedPoint.lean" > "$build_dir/parent.log"
lean -j 2 -DwarningAsError=true "$build_dir/FractionalCover.lean" | tee "$build_dir/proof.log"
python3 research/causal-cover/audit.py "$build_dir/proof.log"
python3 research/causal-cover/check.py
python3 -O research/causal-cover/check.py
