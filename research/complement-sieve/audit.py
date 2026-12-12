import re
import sys
from pathlib import Path
root=Path(__file__).parent
expected=set()
for p in root.glob("*.lean"):
    s=p.read_text()
    s=re.sub(r"/-.*?-/","",s,flags=re.S)
    s=re.sub(r"--[^\n]*","",s)
    if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b",s):
        raise RuntimeError(("proof bypass",p))
    expected.update("Erdos460.ComplementSieve."+v for v in re.findall(r"#print axioms (\w+)",s))
if len(expected)!=29:
    raise RuntimeError(("unexpected audit inventory",len(expected)))
rows=re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",Path(sys.argv[1]).read_text())
if len(rows)!=len(expected) or {x[0] for x in rows}!=expected:
    raise RuntimeError("missing or duplicate audit")
for name,ax in rows:
    if {x.strip() for x in ax.split(",") if x.strip()}-{"propext","Classical.choice","Quot.sound"}:
        raise RuntimeError((name,ax))
print("PASS 29 named declarations; standard axioms only")

