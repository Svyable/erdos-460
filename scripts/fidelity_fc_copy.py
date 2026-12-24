#!/usr/bin/env python3
"""Check that the local FC460Reference.lean definition block is the upstream FC block.

Normalisation: from "/-- Selected values through" up to the first statement docstring
("/--\\nLet $a_0") upstream, or "end FCReference.Erdos460" locally; trailing spaces stripped
per line, the block stripped.  Usage: fidelity_fc_copy.py LEDGER LOCAL [UPSTREAM]
"""
import hashlib, json, sys

def block(s: str) -> str:
    rest = s[s.index("/-- Selected values through"):]
    ends = [i for i in (rest.find("/--\nLet $a_0"), rest.find("end FCReference.Erdos460")) if i >= 0]
    return "\n".join(l.rstrip() for l in rest[:min(ends)].splitlines()).strip()

def h(path: str) -> str:
    return hashlib.sha256(block(open(path).read()).encode()).hexdigest()

ledger = json.load(open(sys.argv[1]))
want = next(s["def_block_sha256"] for s in ledger["sources"] if s["id"] == "FC460")
ok = True
for p in sys.argv[2:]:
    got = h(p)
    print(p, got)
    ok &= got == want
print("FC definition block", "matches" if ok else "DIFFERS from", "the ledger:", want)
sys.exit(0 if ok else 1)
