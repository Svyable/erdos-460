import re,pathlib as p,sys
names = [i.split()[-1] for i in p.Path('Audit460.lean').read_text().splitlines() if i.startswith('#print axioms ')]
assert names and len(set(names))==len(names)
rows=p.Path(sys.argv[1]).read_text().splitlines()
assert len(rows)==len(names),(len(rows),len(names))
for n,row in zip(names,rows):
 if row == f"'{n}' does not depend on any axioms": continue
 match=re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]",row)
 assert match and match[1]==n and set(match[2].split(', ')) <= {'propext','Classical.choice','Quot.sound'},row
print('Named audit passed',len(names))
