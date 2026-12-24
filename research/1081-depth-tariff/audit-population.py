"""Fail closed on missing, duplicate, or nonstandard axiom audit output."""
from pathlib import Path
import re
import sys
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
EXPECTED = {
    "audit-transfer.log": "primeResidual_pos primeResidual_le_one factorial_totient_eq ownerCount_le_density_plus_period properSum_frequently_le_of_eventual_ledger",
    "audit-band.log": "bandBase_square_le levelTail_geometric",
    "audit-prefix.log": "densityCutoff_spec primeResidual_succ limitingPrefix_succ limitingPrefix_eight limitingPrefix_le",
    "audit-finite-tail.log": "bandLevel_gt_iff levelTail_weighted_le farBand_tail_le finiteTail_le",
    "audit-actual.log": "finiteHead_le mixedLedger_le exists_small_tail eventual_ledger_two properSum_frequently_le_two",
    "audit-sharp.log": "five_prime_neck sharp_limitingPrefix_le mixedLedger_le_of_cap exists_small_tail_at eventual_ledger_nineteen_tenths eventual_proper_prefix_nineteen_tenths eventual_badEndpoints_cost_nineteen_tenths eventual_goodEndpoints_four_21_40",
    "audit-population.log": "eventual_proper_prefix_two eventual_badEndpoints_cost good_add_bad_card eventual_goodEndpoints_four properSum_le_of_goodEndpoint",
}
for file, names in EXPECTED.items():
    text = Path(file).read_text()
    for name in names.split():
        matches = re.findall(r"'"+re.escape("Erdos460.CutoffOptimizer."+name)+r"' depends on axioms:\s*\[([^\]]*)\]",text)
        if len(matches) != 1:
            sys.exit(f"{file}: expected exactly one audit for {name}, got {len(matches)}")
        axioms = {a.strip() for a in matches[0].split(",") if a.strip()}
        if not axioms <= ALLOWED:
            sys.exit(f"{name}: disallowed axioms {axioms-ALLOWED}")
        print(f"AXIOM AUDIT PASS {name}: {sorted(axioms)}")
print("ALL POPULATION AXIOM AUDITS PASS")
