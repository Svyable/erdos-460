#!/usr/bin/env python3
"""Check a fidelity ledger (schema svyable-fidelity-ledger/v1) against a Lean extract.

The ledger is written by people: what each definition is supposed to mean, where that meaning
comes from, which frozen tests, planted wrong definitions and witnesses back it, and the level
it has earned.  The extract is written by Lean (fidelity/LedgerExtract.lean): fingerprints,
dependencies, statement closures and axioms.  This script refuses any ledger the extract does
not support, and recomputes every theorem's trust as the minimum effective level of the
definitions beneath its statement.

Levels:  -1 FALSIFIED, 0 STALE, 1 READ, 2 TESTED, 3 WITNESSED, 4 AGREED.

Rules (all enforced):
  * effective(d) = min(level(d), effective(e) for every repository definition e that d uses);
    a definition whose fingerprint no longer matches the ledger is STALE (0).
  * level >= 1 needs a source citation and a reading; >= 2 needs a frozen-test check and at
    least one planted wrong definition, every one rejected; >= 3 needs a witness; 4 needs an
    agreement theorem.  Every named Lean declaration must exist and use only the standard
    axioms, and the definition must occur in the closure of at least one of its checks.
  * trust(theorem) = min effective level over the source definitions in its statement
    (conclusion and hypotheses).  Definitions used only inside proofs do not count.
  * a "wall" (an unproved hypothesis predicate) may occur only in a theorem's hypotheses;
    the theorem is then conditional.  Every repository definition in a statement closure must
    be recorded as a source definition or a wall.
  * frozen-test files must match their recorded sha256.

Method credit: Anthropic and David Jordan's Golden Library (formal-math-library), whose
conductor caps each result's faithfulness by its weakest dependency and drops dependents to
draft when a definition is unfrozen.

Usage:
  fidelity_ledger.py LEDGER EXTRACT [--root DIR]     check, print the trust table
  fidelity_ledger.py LEDGER EXTRACT --self-test      also prove the checker catches a change
"""
from __future__ import annotations

import argparse
import copy
import hashlib
import json
import pathlib
import sys

SCHEMA = "svyable-fidelity-ledger/v1"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
NAMES = {-1: "FALSIFIED", 0: "STALE", 1: "READ", 2: "TESTED", 3: "WITNESSED", 4: "AGREED"}
CHECK_KEYS = ("verified_by", "planted", "witness", "agreement")


class Result:
    def __init__(self) -> None:
        self.errors: list[str] = []
        self.effective: dict[str, int] = {}
        self.trust: dict[str, int | None] = {}
        self.conditional: dict[str, bool] = {}

    def err(self, msg: str) -> None:
        self.errors.append(msg)


def check(ledger: dict, extract: dict, root: pathlib.Path) -> Result:
    r = Result()
    if ledger.get("schema") != SCHEMA:
        r.err(f"ledger schema is {ledger.get('schema')!r}, expected {SCHEMA!r}")
    if extract.get("missing"):
        r.err(f"declarations named in the ledger but absent from Lean: {extract['missing']}")
    consts: dict = extract.get("constants", {})
    thms: dict = extract.get("theorems", {})

    def lean_ok(decl: str, where: str) -> dict | None:
        t = thms.get(decl)
        if t is None:
            r.err(f"{where}: {decl} not in the extract")
            return None
        bad = set(t["axioms"]) - STANDARD
        if bad:
            r.err(f"{where}: {decl} uses non-standard axioms {sorted(bad)}")
        return t

    # Frozen tests: the file and the Lean declarations holding the table.
    frozen_ids = set()
    for ft in ledger.get("frozen_tests", []):
        frozen_ids.add(ft["id"])
        p = root / ft["file"]
        if not p.exists():
            r.err(f"frozen test file {ft['file']} missing")
        else:
            h = hashlib.sha256(p.read_bytes()).hexdigest()
            if h != ft["sha256"]:
                r.err(f"frozen test file {ft['file']} changed: sha256 {h} != {ft['sha256']}")
        for d in ft.get("decls", []):
            c = consts.get(d["decl"])
            if c is None or c["fingerprint"] != d["fingerprint"]:
                got = None if c is None else c["fingerprint"]
                r.err(f"frozen table {d['decl']} changed: fingerprint {got} != {d['fingerprint']}")

    defs = {d["decl"]: d for d in ledger.get("definitions", [])}
    walls = {w["decl"]: w for w in ledger.get("walls", [])}
    for name in set(defs) & set(walls):
        r.err(f"{name} is recorded both as a source definition and as a wall")

    for w in walls.values():
        c = consts.get(w["decl"])
        if c is None:
            r.err(f"wall {w['decl']} not in the extract")
        elif c["fingerprint"] != w["fingerprint"]:
            r.err(f"wall {w['decl']} changed: fingerprint {c['fingerprint']} != {w['fingerprint']}")
        for k in CHECK_KEYS:
            for e in w.get(k, []):
                lean_ok(e["decl"], f"wall {w['decl']}")

    # Own level of each definition, after the evidence requirements.
    own: dict[str, int] = {}
    for name, d in defs.items():
        lvl = int(d["level"])
        c = consts.get(name)
        if c is None:
            r.err(f"definition {name} not in the extract")
            own[name] = 0
            continue
        if c["fingerprint"] != d["fingerprint"]:
            r.err(f"definition {name} changed (fingerprint {c['fingerprint']} != "
                  f"{d['fingerprint']}): STALE until re-verified and re-recorded")
            own[name] = 0
            continue
        if lvl < 0:
            own[name] = lvl
            continue
        closure: set[str] = set()
        for k in CHECK_KEYS:
            for e in d.get(k, []):
                t = lean_ok(e["decl"], f"definition {name}")
                if t is not None:
                    closure |= set(t["conclusion_closure"]) | set(t["hypothesis_closure"])
        need: list[str] = []
        if lvl >= 1 and not (d.get("source") and d.get("reading")):
            need.append("a source citation and a reading")
        if lvl >= 2:
            if not any(e.get("kind") == "frozen" for e in d.get("verified_by", [])):
                need.append("a frozen-test check")
            for t in d.get("frozen_tests", []):
                if t not in frozen_ids:
                    need.append(f"frozen test set {t!r} to exist")
            planted = d.get("planted", [])
            if not planted:
                need.append("at least one planted wrong definition")
            for e in planted:
                if e.get("result") != "rejected":
                    need.append(f"planted {e['decl']} to be rejected")
        if lvl >= 3 and not d.get("witness"):
            need.append("a nondegenerate witness")
        if lvl >= 4 and not d.get("agreement"):
            need.append("an agreement theorem")
        if lvl >= 2 and name not in closure:
            need.append("the definition to occur in the closure of one of its checks")
        if need:
            r.err(f"definition {name} claims level {lvl} ({NAMES.get(lvl)}) but lacks: "
                  + "; ".join(need))
            own[name] = min(lvl, 1 if d.get("source") and d.get("reading") else 0)
        else:
            own[name] = lvl
        for dep in c["deps"]:
            if dep not in defs:
                where = "a wall" if dep in walls else "unrecorded"
                r.err(f"definition {name} uses {dep}, which is {where}")

    # Effective level: minimum over the repository definitions beneath.
    def eff(name: str, stack: tuple = ()) -> int:
        if name in r.effective:
            return r.effective[name]
        if name in stack:
            return own.get(name, 0)
        v = own.get(name, 0)
        for dep in consts.get(name, {}).get("deps", []):
            if dep in defs:
                v = min(v, eff(dep, stack + (name,)))
            else:
                v = min(v, 0)
        r.effective[name] = v
        return v

    for name in defs:
        eff(name)

    for t in ledger.get("theorems", []):
        name = t["decl"]
        x = lean_ok(name, f"theorem {name}")
        if x is None:
            continue
        cc, hc = set(x["conclusion_closure"]), set(x["hypothesis_closure"])
        if cc != set(t["conclusion_closure"]):
            r.err(f"theorem {name}: conclusion closure is {sorted(cc)}, ledger has "
                  f"{sorted(t['conclusion_closure'])}")
        if hc != set(t["hypothesis_closure"]):
            r.err(f"theorem {name}: hypothesis closure is {sorted(hc)}, ledger has "
                  f"{sorted(t['hypothesis_closure'])}")
        for n in cc | hc:
            if n not in defs and n not in walls:
                r.err(f"theorem {name}: statement uses unrecorded definition {n}")
        for n in cc & set(walls):
            r.err(f"theorem {name}: wall {n} occurs in the conclusion")
        src = [n for n in cc | hc if n in defs]
        trust = min((r.effective[n] for n in src), default=None)
        cond = bool(hc & set(walls))
        r.trust[name], r.conditional[name] = trust, cond
        if trust != t.get("trust"):
            r.err(f"theorem {name}: trust is {trust}, ledger claims {t.get('trust')}")
        if cond != bool(t.get("conditional")):
            r.err(f"theorem {name}: conditional is {cond}, ledger claims {t.get('conditional')}")
    return r


def table(ledger: dict, r: Result) -> str:
    rows = ["definition | own | effective", "---|---|---"]
    for d in ledger.get("definitions", []):
        n = d["decl"]
        rows.append(f"{n} | {d['level']} | {r.effective.get(n)} {NAMES.get(r.effective.get(n), '')}")
    rows += ["", "theorem | trust | conditional", "---|---|---"]
    for t in ledger.get("theorems", []):
        n = t["decl"]
        v = r.trust.get(n)
        rows.append(f"{n} | {v} {NAMES.get(v, 'BASE') if v is not None else 'BASE'} | "
                    f"{r.conditional.get(n)}")
    return "\n".join(rows)


def self_test(ledger: dict, extract: dict, root: pathlib.Path) -> None:
    """Change one definition's fingerprint and one planted result; the checker must notice."""
    base = check(ledger, extract, root)
    assert not base.errors, base.errors
    users: dict[str, list[str]] = {}
    for t in ledger["theorems"]:
        x = extract["theorems"][t["decl"]]
        for n in set(x["conclusion_closure"]) | set(x["hypothesis_closure"]):
            users.setdefault(n, []).append(t["decl"])
    target = max((d["decl"] for d in ledger["definitions"]), key=lambda n: len(users.get(n, [])))
    ex = copy.deepcopy(extract)
    ex["constants"][target]["fingerprint"] = "0x" + "f" * 16
    r = check(ledger, ex, root)
    assert any("changed" in e and target in e for e in r.errors), r.errors
    assert r.effective[target] == 0
    for n, c in extract["constants"].items():
        if target in c["deps"] and n in r.effective:
            assert r.effective[n] == 0, (n, r.effective[n])
    for t in users.get(target, []):
        assert r.trust[t] == 0, (t, r.trust[t])
    print(f"self-test: changing {target} made it STALE and dropped "
          f"{len(users.get(target, []))} theorem(s) to trust 0")

    lg = copy.deepcopy(ledger)
    d = next(d for d in lg["definitions"] if int(d["level"]) >= 2 and d.get("planted"))
    d["planted"][0]["result"] = "survived"
    r = check(lg, extract, root)
    assert any(d["decl"] in e and "rejected" in e for e in r.errors), r.errors
    assert r.effective[d["decl"]] <= 1
    print(f"self-test: a surviving planted definition capped {d['decl']} at "
          f"{r.effective[d['decl']]}")

    lg = copy.deepcopy(ledger)
    t = next(t for t in lg["theorems"] if t["conclusion_closure"])
    dropped = t["conclusion_closure"].pop()
    r = check(lg, extract, root)
    assert any("conclusion closure" in e for e in r.errors), r.errors
    print(f"self-test: an unrecorded closure member ({dropped}) is refused")


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("ledger")
    ap.add_argument("extract")
    ap.add_argument("--root", default=".")
    ap.add_argument("--self-test", action="store_true")
    a = ap.parse_args()
    ledger = json.loads(pathlib.Path(a.ledger).read_text())
    extract = json.loads(pathlib.Path(a.extract).read_text())
    root = pathlib.Path(a.root)
    r = check(ledger, extract, root)
    print(table(ledger, r))
    if r.errors:
        print("\nFIDELITY LEDGER REFUSED:", file=sys.stderr)
        for e in r.errors:
            print("  - " + e, file=sys.stderr)
        return 1
    print("\nfidelity ledger OK")
    if a.self_test:
        self_test(ledger, extract, root)
    return 0


if __name__ == "__main__":
    sys.exit(main())
