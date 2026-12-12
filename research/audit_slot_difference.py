import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
modules = ["AcquisitionFixedPoint", "SeedRetirement", "OwnerProfile", "SlotDifference", "ForcedOwnerMask"]
expected = {
    "Erdos460.SlotDifference": set("""shifted_determinant_ne common_modulus_add_lt common_modulus_sub_lt shifted_slot_gap_dvd opposite_slot_gap_dvd same_owner_slot_difference_product_lt same_owner_slot_difference_power_lt cross_remainder_ne common_modulus_remainder_lt hit_lt_window common_modulus_window_lt same_owner_difference_window_lt same_owner_difference_window_power_lt""".split()),
    "Erdos460.ForcedOwnerMask": set("""prime_not_dvd_consecutive rough_forced mask_owner_rough small_prime_excluded mask_target_prime unique_earlier_blocker forced_owner_unique_targets residue_small_excluded residue_mask_target_prime residue_forced_owner_unique_targets mask_smooth_tail_support""".split())
}
allowed = {"propext", "Classical.choice", "Quot.sound"}
pattern = re.compile(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)")
reports = []
for module in modules:
    source = (ROOT / (module + ".lean")).read_text()
    if re.search(r"\b(sorry|admit|native_decide)\b|^\s*(axiom|constant)\s", source, re.M):
        raise SystemExit("Forbidden admission in " + module)
    log = (Path(sys.argv[1]) / (module + ".log")).read_text()
    rows = list(pattern.finditer(log))
    if not rows:
        raise SystemExit("Missing axiom reports for " + module)
    for row in rows:
        name, axioms = row.groups()
        actual = {x.strip() for x in (axioms or "").split(",") if x.strip()}
        if not actual <= allowed:
            raise SystemExit(("Nonstandard axiom", name, actual))
        reports.append(name)
for namespace, names in expected.items():
    found = [name.removeprefix(namespace + ".") for name in reports if name.startswith(namespace + ".")]
    if set(found) != names or len(found) != len(names):
        raise SystemExit(("Named audit mismatch", namespace, found, names))
print("24 exact named new audits PASS; dependency reports standard only")
