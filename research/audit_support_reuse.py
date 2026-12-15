#!/usr/bin/env python3
"""Require exact declaration inventories and only Lean's standard axioms."""
from pathlib import Path
import re
import sys

EXPECTED = {
    "Erdos460.PrimeReuseCore.": set("""
        rowSum_split peel_subset peel_avoids legal_batch_bound
        peel_prime_budget peel_weight_bound zero_degree_keeps_mass
        surviving_legal_not_peeled rowSum_mask peel_cut_transfer
        maximal_peel_exists exists_legal_reuse_core
    """.split()),
    "Erdos460.SupportDeadlines.": set("""
        exceptional_cofactor_period acquired_prime_corridor late_support_prime_deadline
        multiple_gap_barrier late_support_prime_corridor late_support_barrier
        own_support_max greedy_own_support_max own_support_prime_deadline
        own_support_prime_window prime_of_finite_check greedy_of_finite_check
        greedy4 greedy5 greedy8 greedy13 greedy14 greedy56
        period_sharp_anchor period_sharp_positive proper_support_example
        corridor_two_sharp unit_boundary composite_cofactor_falsifier
        weak_future_boundary weak_future_positive nonunit_prime_product_minimum
    """.split()),
}
EXPECTED["Erdos460.SupportReuseBridge."] = set("""
    legal_prime_corridor surviving_core_corridor greedy33 legal33
    legal33_strict_extension legal33_corridor_application legal13_no_free_second_period
""".split())
EXPECTED["Erdos460.NearPeriodBudget."] = set("""
    hit_slot_unique fixed_hit_primary_dvd separated_divisor_budget
    fixed_period_budget repeated_primary_falsifier
""".split())
EXPECTED["Erdos460.CoreCorridorFalsifier."] = set("""
    greedy106 actual_acquisitions legal_labels_exact old_corridor_factors
    two_target_long_period_falsifier graph_complete stable_two_row_core
""".split())
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REPORT = re.compile(
    r"^'([^'\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)[ \t]*$",
    re.MULTILINE,
)

def verify(text):
    seen = {prefix: [] for prefix in EXPECTED}
    matches = list(REPORT.finditer(text))
    starts = {m.start() for m in matches}
    for start in re.finditer(r"^'[^'\n]+' (?:depends|does not depend)", text, re.MULTILINE):
        if start.start() not in starts:
            raise ValueError("Malformed axiom report")
    for match in matches:
        name, axioms = match.groups()
        found = {a.strip() for a in (axioms or "").split(",") if a.strip()}
        if not found <= ALLOWED:
            raise ValueError(f"Nonstandard axiom dependency: {name}: {sorted(found)}")
        for prefix in EXPECTED:
            if name.startswith(prefix):
                seen[prefix].append(name[len(prefix):])
    for prefix, expected in EXPECTED.items():
        if len(seen[prefix]) != len(expected) or set(seen[prefix]) != expected:
            raise ValueError(f"Missing, extra, or duplicated reports: {prefix}: {seen[prefix]}")
    return sum(map(len, seen.values()))

def parser_controls():
    names = [prefix+name for prefix, values in EXPECTED.items() for name in sorted(values)]
    good = "\n".join(f"'{name}' does not depend on any axioms" for name in names)
    verify(good)
    wrapped = good.replace(
        f"'{names[0]}' does not depend on any axioms",
        f"'{names[0]}' depends on axioms: [propext,\n Classical.choice, Quot.sound]",
    )
    verify(wrapped)
    bad = [
        good + "\n" + good.splitlines()[0],
        "\n".join(good.splitlines()[1:]),
        good.replace("does not depend on any axioms", "depends on axioms: [unexpectedAx]", 1),
        good.replace("does not depend on any axioms", "depends on axioms: [propext", 1),
    ]
    for candidate in bad:
        try:
            verify(candidate)
        except ValueError:
            pass
        else:
            raise RuntimeError("A negative audit control was accepted")

def main():
    parser_controls()
    directory = Path(sys.argv[1])
    names = ("AcquisitionFixedPoint", "SeedRetirement", "OwnerCuts", "PrimeTicket",
             "PrimeReuseCore", "SupportDeadlines", "SupportReuseBridge", "NearPeriodBudget", "CoreCorridorFalsifier")
    combined = "\n".join((directory/(name+".log")).read_text() for name in names)
    count = verify(combined)
    print(f"PASS: {count} exact new axiom reports; all printed dependencies standard-only.")
    print("PASS: axiom-free and wrapped reports; duplicate/missing/custom/malformed controls.")

if __name__ == "__main__":
    main()
