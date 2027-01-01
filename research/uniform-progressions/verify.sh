#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if [[ "${1:-}" != "--env-ready" ]]; then
  lake exe cache get $(awk '/^public import Mathlib\./ {print $3}' Uniform460.lean)
  exec lake env bash verify.sh --env-ready
fi
lean --version | grep 'version 4.36.0,'
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build:${LEAN_PATH:-}"
lean -j1 -DElab.async=false -DwarningAsError=true -o "$build/Uniform460.olean" Uniform460.lean | tee "$build/log"
python3 audit.py "$build/log"
leanchecker -v Uniform460
python3 check.py
