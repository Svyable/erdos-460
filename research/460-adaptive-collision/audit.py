from pathlib import Path
import re
src=Path("AdaptiveCollision.lean").read_text()
if re.search(r"\b(sorry|admit|native_decide)\b|^\s*axiom\s+",src,re.M): raise SystemExit("Admission or custom axiom token")
text=Path("audit.log").read_text()
allowed={"propext","Classical.choice","Quot.sound"}
for name in ["large_prime_unique","adaptive_pair_budget","adaptive_weighted_pair_budget","adaptive_discounted_collision_budget","exact_control","lower_mgf_falsifier","conditional_variance_falsifier"]:
    got=re.findall(r"'"+re.escape("AdaptiveCollision."+name)+r"' depends on axioms:\s*\[([^\]]*)\]",text)
    if len(got)!=1: raise SystemExit("Missing or duplicate audit: "+name)
    axioms={a.strip() for a in got[0].split(",") if a.strip()}
    if not axioms<=allowed: raise SystemExit("Disallowed axioms: "+repr(axioms-allowed))
    print("AXIOM AUDIT PASS",name,sorted(axioms))
print("ALL ADAPTIVE COLLISION AUDITS PASS")
