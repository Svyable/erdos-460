#!/usr/bin/env bash
# Exact-head Lean 4.36.0, no Mathlib; clean independent OLean build.
set -euo pipefail
LEANBIN="${LEANBIN:-$(elan which lean)}"
DIR="$(mktemp -d)"
trap 'rm -rf "$DIR"' EXIT
"$LEANBIN" -DwarningAsError=true -o "$DIR/Cut.olean" research/causal-cut/Cut.lean
"$LEANBIN" -DwarningAsError=true -o "$DIR/Capacity.olean" research/multiplicative-capacity/Capacity.lean
LEAN_PATH="$DIR" "$LEANBIN" -DwarningAsError=true -o "$DIR/Integrated.olean" research/multiplicative-capacity/Integrated.lean
LEAN_PATH="$DIR" "$LEANBIN" -DwarningAsError=true -o "$DIR/Supply.olean" research/rough-cofactor-supply/Supply.lean
LEAN_PATH="$DIR" "$LEANBIN" -DwarningAsError=true -o "$DIR/Middle.olean" research/rough-cofactor-supply/Middle.lean
LEAN_PATH="$DIR" "$LEANBIN" -DwarningAsError=true -o "$DIR/Prime.olean" research/primorial-prefix/Prime.lean
LEAN_PATH="$DIR" "$LEANBIN" -DwarningAsError=true -o "$DIR/Multiple.olean" research/primorial-prefix/Multiple.lean
LEAN_PATH="$DIR" "$LEANBIN" -DwarningAsError=true -o "$DIR/Rational.olean" research/rational-middle-reduction/Rational.lean
LEAN_PATH="$DIR" "$LEANBIN" -DwarningAsError=true -o "$DIR/Causal.olean" research/chronological-cover/Causal.lean
LEAN_PATH="$DIR" "$LEANBIN" -DwarningAsError=true -o "$DIR/Prefix.olean" research/chronological-cover/Prefix.lean
LEAN_PATH="$DIR" "$LEANBIN" -DwarningAsError=true -o "$DIR/Spacing.olean" research/chronological-cover/Spacing.lean
LEAN_PATH="$DIR" "$LEANBIN" -DwarningAsError=true -o "$DIR/Height.olean" research/chronological-cover/Height.lean
LEAN_PATH="$DIR" "$LEANBIN" -DwarningAsError=true -o "$DIR/SpacingBudget.olean" research/chronological-cover/SpacingBudget.lean
LEAN_PATH="$DIR" "$LEANBIN" -DwarningAsError=true research/chronological-cover/Adversary.lean
LEAN_PATH="$DIR" "$LEANBIN" -DwarningAsError=true research/chronological-cover/HeightCost.lean
