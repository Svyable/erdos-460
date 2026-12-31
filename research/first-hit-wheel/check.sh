#!/usr/bin/env bash
set -euo pipefail
mode="${1:-core}"
case "$mode" in core|weight) ;; *) exit 2 ;; esac
here="$(cd "$(dirname "$0")" && pwd)"
repo="$(cd "$here/../.." && pwd)"
out="$here/evidence/$mode"
mkdir -p "$out"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
cp "$repo/research/AcquisitionFixedPoint.lean" "$repo/research/CausalPeeling.lean" "$repo/research/shift-tail/ShiftTail.lean" "$here/SignedFirstHit.lean" "$here/HalfRoughFirstHit.lean" "$tmp/"
git -C "$repo" rev-parse HEAD > "$out/commit.txt"
lean --version > "$out/toolchain.txt"
lean_bin="$(lean --print-prefix)/bin/lean"
checker_bin="$(lean --print-prefix)/bin/leanchecker"
if [[ "$mode" == weight ]]; then
  cp "$repo/research/shift-tail/ShiftTailWeight.lean" "$here/FirstHitWeight.lean" "$tmp/"
  (cd "$here" && lake env printenv LEAN_PATH) > "$tmp/mathlib-path.txt"
  export LEAN_PATH="$tmp:$(cat "$tmp/mathlib-path.txt")"
else
  export LEAN_PATH="$tmp"
fi
(
  cd "$tmp"
  modules=(AcquisitionFixedPoint CausalPeeling ShiftTail SignedFirstHit HalfRoughFirstHit)
  if [[ "$mode" == weight ]]; then modules+=(ShiftTailWeight FirstHitWeight); fi
  for module in "${modules[@]}"; do
    if ! "$lean_bin" -DwarningAsError=true -o "$module.olean" "$module.lean" > "$out/$module.log" 2>&1; then
      cat "$out/$module.log"
      exit 1
    fi
    cat "$out/$module.log"
  done
  python3 "$here/audit.py" "$tmp" "$out" "${modules[@]}"
  if [[ "$mode" == core ]]; then
    for checked in SignedFirstHit HalfRoughFirstHit; do
      if ! LEAN_NUM_THREADS=1 "$checker_bin" -v "$checked" > "$out/checker-$checked.log" 2>&1; then
        cat "$out/checker-$checked.log"
        exit 1
      fi
      cat "$out/checker-$checked.log"
    done
  fi
)
if [[ "$mode" == core ]]; then
  python3 "$here/replay.py" > "$out/replay.json"
  python3 -O "$here/replay.py" > "$out/replay-optimized.json"
  diff -u "$out/replay.json" "$out/replay-optimized.json"
fi
