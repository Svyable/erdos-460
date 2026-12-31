from pathlib import Path
import re

src = Path("SignedKernel.lean").read_text()
for forbidden in [r"\bsorry\b", r"\badmit\b", r"\bnative_decide\b", r"(?m)^\s*axiom\s", r"\bunsafe\b"]:
    if re.search(forbidden, src):
        raise SystemExit("Forbidden proof escape: " + forbidden)
expected = re.findall(r"(?m)^#print axioms (\S+)", src)
log = Path("axioms.log").read_text()
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name in expected:
    match = re.search(r"'" + re.escape(name) + r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", log)
    if not match:
        raise SystemExit("Missing axiom evidence for " + name)
    used = set() if match.group(1) is None else {s.strip() for s in match.group(1).split(",") if s.strip()}
    if not used <= allowed:
        raise SystemExit("Unexpected axioms for " + name + ": " + str(used))
print("PASS: " + str(len(expected)) + " declarations; standard axioms only; no source proof escapes.")
