#!/usr/bin/env python3
from pathlib import Path
import re
allowed = {"propext", "Classical.choice", "Quot.sound"}
prefix = "Erdos1210.SemiprimeRounding."
expected = {prefix+x for x in [
    "repeated_factor_lt_width","square_window_product_no_two_small_factors",
    "no_double_repeated_factors","short_larger_factor_large",
    "short_larger_factor_unique","different_short_owners_coprime",
    "owner_class_rounding","owner_tail_budget","owner_tail_uniform",
    "reciprocalWeight_nonneg","prime_feasible_implies_owner_capacity",
    "semiprime_fractional_rounding_owner_capacity","semiprime_fractional_rounding",
    "semiprime_owner_image_subset_small_primes","semiprime_fractional_rounding_sqrt"]}
log = Path("audit.log").read_text()
found = {}
for name,deps in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",log):
    ax = {x.strip() for x in deps.split(",") if x.strip()}
    assert ax <= allowed, (name,ax)
    found[name] = ax
for name in re.findall(r"'([^']+)' does not depend on any axioms",log):
    found[name] = set()
assert set(found) == expected, (expected-set(found),set(found)-expected,log)
for f in Path(".").glob("*.lean"):
    assert not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b", f.read_text()),f
print("PASS:",len(found),"named declarations; standard axioms only")
