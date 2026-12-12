#!/usr/bin/env bash
set -euo pipefail
toolchain=leanprover/lean4:v4.36.0
lean +"$toolchain" --version
git rev-parse HEAD
build_dir="$(mktemp -d)"
trap 'rm -rf "$build_dir"' EXIT
lean +"$toolchain" -j 2 -DwarningAsError=true -o "$build_dir/AcquisitionFixedPoint.olean" research/AcquisitionFixedPoint.lean > "$build_dir/parent.log"
LEAN_PATH="$build_dir" lean +"$toolchain" -j 2 -DwarningAsError=true research/causal-cover/FractionalCover.lean | tee "$build_dir/proof.log"
python3 research/causal-cover/audit.py "$build_dir/proof.log"
python3 research/causal-cover/check.py
python3 -O research/causal-cover/check.py
