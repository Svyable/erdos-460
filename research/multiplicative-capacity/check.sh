#!/usr/bin/env bash
# From repository root. Lean 4.36.0, core only, no Mathlib download.
set -euo pipefail
LEANBIN="${LEANBIN:-$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean}"
DIR="$(mktemp -d)"
trap 'rm -rf "$DIR"' EXIT
"$LEANBIN" -DwarningAsError=true -o "$DIR/Capacity.olean" research/multiplicative-capacity/Capacity.lean
"$LEANBIN" -DwarningAsError=true -o "$DIR/Cut.olean" research/causal-cut/Cut.lean
LEAN_PATH="$DIR" "$LEANBIN" -DwarningAsError=true research/multiplicative-capacity/Integrated.lean
