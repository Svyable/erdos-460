"""Replay the #363 consumer with, without, and again with one declaration.

Run under lake env after compiling the eight modules of the original PR.
All compilations use private search paths. No tracked source is edited.
"""

import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
DONOR = "ExternalWitness"
CLIENT = "ExternalSharp"
NAME = "full_external_shell"
PIN = "f5f34e99f82371207f89d8b147ed28267e0f1610"
BLOBS = {
    HERE / "PrimeShellPath.lean": "178a1798fe8f9606d955c2c3abf02ffeb1ceb4c2",
    HERE / "PrimeShellPacked.lean": "392ba28de7969b0b6e8175555b4b61bc4539d7b2",
    HERE / "AffineCarrierObstruction.lean": "520f65aeef226b366134a7186473b4a95bfc8096",
    HERE / "ExternalRoots.lean": "2dccfd922cb68878b4c60a23ec55bd17d1192fee",
    HERE / "ExternalWitness.lean": "91808fa3e10646b4cdddae6158a3901e1a346941",
    HERE / "ExternalSharp.lean": "60b025542cc4bc1be911f5ae0665be4261854a33",
    HERE.parent / "same-endpoint-path-gap/ShortOwnerSpacing.lean":
        "d7f1755b147d7bf008793412ad7b95cc4f310ad8",
    HERE.parent / "same-endpoint-path-gap/PathGapBudget.lean":
        "3b09f309ab1c736de461c06a6ce7996034f328bd",
    REPO / "lean-toolchain": "00f848359b1cdaf7c12cd6b7acc5b4364752e154",
    REPO / "lake-manifest.json": "97180e6f37bdc6438d5782b7df42edfdee104bd8",
}


def pinned(when_pinned):
    for path, expected in BLOBS.items():
        got = subprocess.check_output(["git", "hash-object", str(path)], text=True).strip()
        if got != expected:
            if when_pinned:
                print(f"Skipping historical #363 experiment, {path.name} differs from {PIN}")
                return False
            raise RuntimeError(f"{path.name} does not match {PIN}")
    print(f"Verified the eight Lean sources, toolchain and manifest at {PIN}", flush=True)
    return True


def without_theorem(source):
    marker = f"theorem {NAME} ("
    audit = f"#print axioms PrimeShellPath.{NAME}\n"
    if source.count(marker) != 1 or source.count(audit) != 1:
        raise ValueError("Expected one declaration and one matching audit")
    start = source.rindex("/--", 0, source.index(marker))
    stop = source.index("/-- Sharpness", start)
    if source[start:stop].count("theorem ") != 1:
        raise ValueError("The removed span contains more than one declaration")
    return (source[:start] + source[stop:]).replace(audit, "")


def test_case(work, mode, donor):
    root = work / mode
    root.mkdir()
    env = dict(os.environ)
    env["LEAN_PATH"] = os.pathsep.join([str(root), env["LEAN_PATH"]])
    (root / f"{DONOR}.lean").write_text(donor)
    (root / f"{CLIENT}.lean").write_bytes((HERE / f"{CLIENT}.lean").read_bytes())
    for module in (DONOR, CLIENT):
        result = subprocess.run(
            ["lean", "-DwarningAsError=true", f"--root={root}", "-o",
             str(root / f"{module}.olean"), str(root / f"{module}.lean")],
            text=True, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        )
        print(f"{mode} {module} exit {result.returncode}", flush=True)
        if mode == "removed" and module == CLIENT:
            errors = [s for s in result.stdout.splitlines() if "error" in s.lower()]
            line = next(i for i, s in enumerate((HERE / f"{CLIENT}.lean").read_text().splitlines(), 1)
                        if f":= {NAME} " in s)
            if (result.returncode != 1 or not errors or
                    f"{CLIENT}.lean:{line}:" not in errors[0] or
                    not re.search(r"unknown (identifier|constant).*\bfull_external_shell\b",
                                  errors[0], flags=re.I)):
                raise RuntimeError(f"Unexpected negative control\n{result.stdout}")
            print(errors[0], flush=True)
        else:
            if result.returncode:
                raise RuntimeError(result.stdout)
            subprocess.run(["leanchecker", "-v", module], env=env, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--when-pinned", action="store_true",
                        help="Skip on future revisions that change the original inputs")
    if not pinned(parser.parse_args().when_pinned):
        raise SystemExit(0)
    original = (HERE / f"{DONOR}.lean").read_text()
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        test_case(work, "baseline", original)
        test_case(work, "removed", without_theorem(original))
        test_case(work, "restored", original)
    print(f"Verified {NAME} -> full_outside_iff on identical client bytes")
