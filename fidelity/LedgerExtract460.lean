/-
Copyright 2026 Sven Hardy Benson
SPDX-License-Identifier: MIT
-/
import LedgerExtract
import FC460Bridge
import RoughDensityOne
import RoughLevBridge
import FidelityChecks460
import FidelityLemmas460
import PlantedMutants460
import LowCountChecks460

/-! Run from the repository root with `lake env lean fidelity/LedgerExtract460.lean`.
Writes `fidelity/extract460.json`, which `scripts/fidelity_ledger.py` checks against
`fidelity/ledger460.json`. -/

#eval FidelityLedger.run "fidelity/ledger460.json" "fidelity/extract460.json"
