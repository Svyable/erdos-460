#!/usr/bin/env bash
# From repo root. Core Lean 4.36.0; isolated OLean build, warning-free.
set -euo pipefail
LEANBIN="${LEANBIN:-$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean}"
DIR="$(mktemp -d)"
trap 'rm -rf "$DIR"' EXIT
"$LEANBIN" -DwarningAsError=true -o "$DIR/Cut.olean" research/causal-cut/Cut.lean
"$LEANBIN" -DwarningAsError=true -o "$DIR/Capacity.olean" research/multiplicative-capacity/Capacity.lean
LEAN_PATH="$DIR" "$LEANBIN" -DwarningAsError=true -o "$DIR/Integrated.olean" research/multiplicative-capacity/Integrated.lean
LEAN_PATH="$DIR" "$LEANBIN" -DwarningAsError=true -o "$DIR/Supply.olean" research/rough-cofactor-supply/Supply.lean
LEAN_PATH="$DIR" "$LEANBIN" -DwarningAsError=true -o "$DIR/Middle.olean" research/rough-cofactor-supply/Middle.lean
LEAN_PATH="$DIR" "$LEANBIN" -DwarningAsError=true -o "$DIR/Prime.olean" research/primorial-prefix/Prime.lean
LEAN_PATH="$DIR" "$LEANBIN" -DwarningAsError=true -o "$DIR/Multiple.olean" research/primorial-prefix/Multiple.lean
LEAN_PATH="$DIR" "$LEANBIN" -DwarningAsError=true research/primorial-prefix/PrefixMiddle.lean
