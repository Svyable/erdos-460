"""Check transitive proof dependencies of the exact kernel-to-row adapter."""
from pathlib import Path
import hashlib
import re
import sys


def require(ok, message):
    if not ok:
        raise AssertionError(message)


def main():
    require(len(sys.argv) == 2, "usage: audit_kernel_rows.py AXIOM_LOG")
    source_path = Path(__file__).with_name("KernelRowTransfer.lean")
    source = source_path.read_text()
    forbidden = r"\b(sorry|admit|axiom|unsafe|native_decide|run_tac|run_elab|extern|implemented_by|elab|macro)\b"
    require(re.search(forbidden, source) is None, "proof escape in adapter source")
    require(re.findall(r"^import (.+)$", source, re.M) ==
            ["EmpiricalMomentTransfer", "SignedKernelRat"], "unexpected adapter import")
    expected = {
        "empirical_centered_second_moment_le_of_divisorKernels",
        "sumOn_forwardTail_eq_positiveSum", "forwardTail_cons",
        "tailRow_eq_kernel_weightedSum", "tailRow_nonpos_of_divisorKernel",
        "tailRowsNonpos_forwardTail", "tailRowsNonpos_of_divisorKernels",
    }
    printed = re.findall(r"^#print axioms (\w+)$", source, re.M)
    require(len(printed) == len(expected) and set(printed) == expected, "adapter audit coverage")
    log = Path(sys.argv[1]).read_text()
    prefix = r"'Erdos460\.KernelRowTransfer\.(\w+)' "
    entries = re.findall(prefix + r"depends on axioms: \[([^\]]*)\]", log)
    entries.extend((name, "") for name in
                   re.findall(prefix + r"does not depend on any axioms", log))
    require(len(entries) == len(expected) and {n for n, _ in entries} == expected,
            "missing or repeated adapter axiom report")
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for name, raw in entries:
        used = {x.strip() for x in raw.split(",") if x.strip()}
        require(used <= allowed, name + ": unexpected axioms " + repr(used - allowed))
    print("ADAPTER AXIOM AUDIT:", len(expected), "exports; standard axioms only")
    print("ADAPTER SHA256:", hashlib.sha256(source_path.read_bytes()).hexdigest())


if __name__ == "__main__":
    main()
