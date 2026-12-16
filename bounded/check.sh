#!/usr/bin/env bash
# Compile PeriodRigidity with warnings as errors and audit transitive axioms.
set -euo pipefail
cd "$(dirname "$0")"
lake exe cache get
lake build Bounded.PeriodRigidity
lake env lean -DwarningAsError=true Bounded/PeriodRigidity.lean
lake env lean Bounded/Audit.lean | tee axioms.log
python3 audit_axioms.py axioms.log
