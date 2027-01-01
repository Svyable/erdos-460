import re, sys
from pathlib import Path
wanted = set(re.findall(r"^#print axioms (\S+)", Path('Uniform460.lean').read_text(), re.M))
raw = Path(sys.argv[1]).read_text()
found = set()
for name, used in re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", raw):
    found.add(name)
    invalid = set(used.replace(',', ' ').split()) - {'propext', 'Classical.choice', 'Quot.sound'}
    if invalid:
        raise SystemExit(f'Unexpected axiom in {name} {invalid}')
if found != wanted or not found:
    raise SystemExit(f'Inconsistent audit {found ^ wanted}')
print('Named axiom checks passed',len(wanted))
