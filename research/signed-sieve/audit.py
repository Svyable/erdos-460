"""Compile exact theorem targets and reject every nonstandard transitive axiom."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[2]
OUT = Path(os.environ.get("AUDIT_DIR", "/tmp/erdos460-certificate-audit"))
OUT.mkdir(parents=True, exist_ok=True)
LEAN = os.environ.get("LEAN", "lean")
TARGETS = {
    "research/signed-sieve/Prefix.lean": (
        "Erdos460.SignedSieve",
        ["positive_multiples", "abel_identity", "kernel_prefix_exact",
         "defect_nonneg", "normalized_prefix_exact", "normalized_weighted_row_nonpos"]),
    "research/signed-sieve/Variance.lean": (
        "Erdos460.SignedSieve.Variance",
        ["variance_weighted_matrix", "symmetric_matrix_sum", "variance_le_diagonal",
         "upper_row_eq_shift", "variance_le_diagonal_of_tail_rows", "variance_indicator",
         "variance_le_indicator_diagonal", "count_variance_le_mean", "zero_mass_bound",
         "count_zero_mass_bound", "variance_le_diagonal_of_divisor_kernel",
         "variance_le_mean_diagonal_of_divisor_kernel"]),
    "research/signed-sieve/IntegerWitness.lean": (
        "Erdos460.IntegerWitness",
        ["rootDefect_nonneg", "defectSum_eq_moments", "zero_count_budget",
         "zero_free_of_moment_certificate", "two_root_support"]),
    "research/exchange/Blocker.lean": (
        "Erdos460.ExchangeCore",
        ["large_common_divisor_gap", "rough_conflict_gap", "rough_family_admissible",
         "replace_admissible", "selected_divisor_unique", "blocker_gcd_injective",
         "two_support_no_three_blockers", "reciprocal_pair_numerator_pos",
         "two_blocker_exchange_numerator_pos", "rough_coprime_anchor",
         "rough_can_enter_greedy_prefix"]),
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
PATTERN = re.compile(
    r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
)

def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

version = subprocess.run([LEAN, "--version"], capture_output=True, text=True, check=True).stdout.strip()
report = {
    "compiler": version,
    "checkout_sha": os.environ.get("GITHUB_SHA"),
    "head_sha": os.environ.get("HEAD_SHA"),
    "runner_sha256": sha256(Path(__file__)),
    "status": "running",
    "modules": [],
}
env = dict(os.environ, LEAN_PATH=str(ROOT))
try:
    for rel, (namespace, names) in TARGETS.items():
        source = ROOT / rel
        result = subprocess.run(
            [LEAN, "-DwarningAsError=true", "-o", str(source.with_suffix(".olean")), str(source)],
            cwd=ROOT, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            timeout=180,
        )
        (OUT / (source.stem + ".log")).write_text(result.stdout)
        print(result.stdout, end="", flush=True)
        record = {"path": rel, "source_sha256": sha256(source), "exit_code": result.returncode}
        report["modules"].append(record)
        if result.returncode:
            raise RuntimeError(f"Lean failed for {rel}: exit {result.returncode}")
        rows = PATTERN.findall(result.stdout)
        expected = {namespace + "." + name for name in names}
        if len(rows) != len(expected) or {name for name, _ in rows} != expected:
            raise RuntimeError(f"Missing, duplicate, or unexpected axiom audit in {rel}")
        record["axioms"] = {}
        for name, axioms in rows:
            actual = {a.strip() for a in axioms.split(",") if a.strip()}
            if not actual <= ALLOWED:
                raise RuntimeError(f"Forbidden axioms for {name}: {sorted(actual - ALLOWED)}")
            record["axioms"][name] = sorted(actual)
        print(f"PASS: {len(rows)} exact theorem audits in {rel}", flush=True)
    report["status"] = "pass"
    report["audited_declarations"] = sum(len(names) for _, names in TARGETS.values())
except Exception as exc:
    report["status"] = "fail"
    report["error"] = str(exc)
    raise
finally:
    (OUT / "audit.json").write_text(json.dumps(report, indent=2) + "\n")
