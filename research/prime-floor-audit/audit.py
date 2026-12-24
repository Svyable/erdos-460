from pathlib import Path
import re
src=Path("PrimeFloor.lean").read_text()
if re.search(r"\b(sorry|admit|native_decide)\b|^\s*axiom\s+",src,re.M):
    raise SystemExit("Admission/custom axiom token")
text=Path("audit.log").read_text()
allowed={"propext","Classical.choice","Quot.sound"}
for name in ["primeBand_subset","primeBand_disjoint","primeBand_weight_ge","composite_offset_sq","semiprime_of_rough_cube","anchor_plus_bands","one_plus_bands","eventual_floor_of_two_band_supply","floor_3449_of_supply","P2_not_rough_control","rough_cube_iff_prime_or_semiprime","primeBand_union","primeBand_add","shell_weights_eq","anchor_plus_shell_counts","RemoteSupply","missing_prime_plus_bands","eventual_prime_divides_of_near_floor","near_floor_sequence_prime_zero","near_floor_sequence_all_fixed_primes","floor_of_remote_supply","floor_240253_of_supply","near_floor_240253_all_fixed_primes","shortRough","CutoffSupply","short_plus_bands","near_floor_short_mass_zero","compositeRoughBeyondOne","compositeRoughBeyondOne_subset_short","near_floor_composite_mass_zero","floor_add_short_supply","primeOffsets","primeBand_reindex","prime_weight_swap","prime_offset_coprime_wheel","wheel_excludes_prefix","select_drought_remote","wheel_diagonal","exact_short_long_split","full_rough_upper_from_split","pntAP_uniform_over_finite_residues","remote_weight_swap","select_full_rough_from_drought","diagonal_wheel_drought"]:
    got=re.findall(r"'"+re.escape("Erdos460.PrimeFloor."+name)+r"' depends on axioms:\s*\[([^\]]*)\]",text)
    if len(got)!=1: raise SystemExit("Missing or duplicate audit: "+name)
    axioms={a.strip() for a in got[0].split(",") if a.strip()}
    if not axioms<=allowed: raise SystemExit("Disallowed axioms: "+repr(axioms-allowed))
    print("AXIOM AUDIT PASS",name,sorted(axioms))
print("ALL PRIME FLOOR AUDITS PASS")
