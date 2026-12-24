"""Exact rational replay and proof-dependency audit for EmpiricalMomentTransfer."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import hashlib
import re
import sys


def require(ok, message):
    if not ok:
        raise AssertionError(message)


def tail_rows(w, q, pairs):
    return [sum((w[j] * (pairs[i][j] - q[i]*q[j])
                 for j in range(i+1, len(w))), Q(0)) for i in range(len(w))]


def diagonal_budget(w, q):
    return sum((w[i]*w[i]*q[i]*(1-q[i]) for i in range(len(w))), Q(0))


def summary(rows, w, q, pairs):
    count = len(rows)
    size = len(w)
    mean = sum((w[i] * q[i] for i in range(size)), Q(0))
    mass = sum(w, Q(0))
    xs = [sum((w[i] * row[i] for i in range(size)), Q(0)) for row in rows]
    first = [sum((row[i] for row in rows), Q(0)) for i in range(size)]
    second = [[sum((row[i] * row[j] for row in rows), Q(0))
               for j in range(size)] for i in range(size)]
    ref = sum((w[i] * w[j] * pairs[i][j]
               for i in range(size) for j in range(size)), Q(0))
    signed = sum((w[i] * w[j] * (pairs[i][j] - q[i] * q[j])
                  for i in range(size) for j in range(size)), Q(0))
    mse = sum(((x - mean) ** 2 for x in xs), Q(0))
    require(sum(xs, Q(0)) == sum((w[i] * first[i] for i in range(size)), Q(0)),
            "first-moment expansion")
    require(sum((x*x for x in xs), Q(0)) ==
            sum((w[i]*w[j]*second[i][j] for i in range(size)
                 for j in range(size)), Q(0)), "second-moment expansion")
    require(mse == sum((x*x for x in xs), Q(0)) -
            2*mean*sum(xs, Q(0)) + count*mean*mean, "centered expansion")
    require(signed == ref - mean*mean, "signed reference identity")
    symmetric = all(pairs[i][j] == pairs[j][i] for i in range(size) for j in range(size))
    diagonal = all(pairs[i][i] == q[i] for i in range(size))
    if symmetric and diagonal:
        row_values = tail_rows(w, q, pairs)
        upper = sum((w[i]*row_values[i] for i in range(size)), Q(0))
        require(signed == diagonal_budget(w, q) + 2*upper, "full ordered-square identity")
        if all(x >= 0 for x in w) and all(x <= 0 for x in row_values):
            require(signed <= diagonal_budget(w, q), "tail-row assembly")
    return count, mean, mass, first, second, ref, signed, mse


def transfer(rows, w, q, pairs, budget, eps=Q(0), remainder=Q(0)):
    count, mean, mass, first, second, ref, signed, mse = summary(rows, w, q, pairs)
    size = len(w)
    hypotheses = (
        all(x >= 0 for x in w),
        all(0 <= x <= 1 for x in q),
        eps >= 0,
        remainder >= 0,
        signed <= budget,
        all(count*((1-eps)*q[i]-remainder) <= first[i] for i in range(size)),
        all(second[i][j] <= count*((1+eps)*pairs[i][j]+remainder)
            for i in range(size) for j in range(size)),
    )
    precise = count*((1+eps)*budget + 3*eps*mean*mean +
                     remainder*(mass*mass + 2*mean*mass))
    convenient = count*((1+eps)*budget + 3*eps*mean*mean +
                        3*remainder*mass*mass)
    if all(hypotheses):
        require(mse <= precise <= convenient, "finite transfer bound")
    return hypotheses, mse, convenient


def controls():
    half = Q(1, 2)
    weights = [Q(1), Q(1)]
    marginals = [half, half]
    independent = [[half, Q(1, 4)], [Q(1, 4), half]]
    independent_rows = [(Q(a), Q(b)) for a, b in product((0, 1), repeat=2)]
    hs, mse, bound = transfer(independent_rows, weights, marginals, independent, half)
    require(all(hs) and mse == bound == 2, "independent equality fixture")
    require(all(x == 0 for x in tail_rows(weights, marginals, independent)),
            "independent tail rows")

    complementary = [[half, Q(0)], [Q(0), half]]
    hs, mse, bound = transfer([(Q(0), Q(1)), (Q(1), Q(0))],
                              weights, marginals, complementary, Q(0))
    require(all(hs) and mse == bound == 0, "negative covariance fixture")
    require(all(x <= 0 for x in tail_rows(weights, marginals, complementary)),
            "negative tail rows")

    # Coincident indicators have the correct marginals but positive covariance.
    # A diagonal-only reference budget is false here.
    coincident = [[half, half], [half, half]]
    rows = [(Q(0), Q(0)), (Q(1), Q(1))]
    hs, mse, bound = transfer(rows, weights, marginals, coincident, half)
    require(hs[:4] == (True,)*4 and not hs[4] and all(hs[5:]),
            "positive covariance must fail the reference budget")
    require(mse == 2 and bound == 1 and mse > bound, "signed-budget falsifier")
    require(any(x > 0 for x in tail_rows(weights, marginals, coincident)),
            "coincident indicators must fail the tail-row certificate")

    # Lower-triangle mass cannot be inferred from upper rows without symmetry.
    asymmetric = [[half, Q(0)], [Q(1), half]]
    _, _, _, _, _, _, signed, _ = summary(rows, weights, marginals, asymmetric)
    require(all(x <= 0 for x in tail_rows(weights, marginals, asymmetric))
            and signed == 1 and signed > diagonal_budget(weights, marginals),
            "omitted symmetry falsifier")

    # Pair upper estimates alone do not center data at the reference mean.
    hs, mse, bound = transfer([(Q(0),)], [Q(1)], [Q(1)], [[Q(1)]], Q(0))
    require(all(hs[:5]) and not hs[5] and hs[6] and mse == 1 and bound == 0,
            "omitted marginal lower bound falsifier")

    # If the diagonal pair is omitted, this one-coordinate sample has no pair
    # constraints left, yet its centered second moment is positive.
    hs, mse, bound = transfer([(Q(0),), (Q(1),)], [Q(1)], [half],
                              [[Q(1, 4)]], Q(0))
    require(all(hs[:6]) and not hs[6] and mse == half and bound == 0,
            "omitted diagonal pair falsifier")

    # Empty sample and coordinate lists are included in the Lean statement.
    hs, mse, bound = transfer([], [], [], [], Q(0))
    require(all(hs) and mse == bound == 0, "empty-list fixture")

    checked = 0
    for count in (1, 2, 3):
        for rows in product(independent_rows, repeat=count):
            q = [sum((row[i] for row in rows), Q(0))/count for i in range(2)]
            pairs = [[sum((row[i]*row[j] for row in rows), Q(0))/count
                      for j in range(2)] for i in range(2)]
            for w in ([Q(0), Q(1)], [Q(1), Q(1)], [half, Q(2, 3)]):
                _, _, _, _, _, _, signed, _ = summary(rows, w, q, pairs)
                for eps, rem in ((Q(0), Q(0)), (Q(1, 7), Q(1, 11))):
                    hs, mse, bound = transfer(rows, w, q, pairs, signed, eps, rem)
                    require(all(hs), "all exact-table hypotheses must hold")
                    if eps == 0:
                        require(mse == bound, "exact empirical-table equality")
                    checked += 1
    # Three coordinates check the decomposition beyond a single off-diagonal pair.
    triples = [tuple(map(Q, row)) for row in product((0, 1), repeat=3)]
    for count in (1, 2):
        for rows in product(triples, repeat=count):
            q = [sum((row[i] for row in rows), Q(0))/count for i in range(3)]
            pairs = [[sum((row[i]*row[j] for row in rows), Q(0))/count
                      for j in range(3)] for i in range(3)]
            for w in ([Q(1)]*3, [half, Q(2, 3), Q(3, 4)]):
                _, _, _, _, _, _, signed, _ = summary(rows, w, q, pairs)
                for eps, rem in ((Q(0), Q(0)), (Q(1, 7), Q(1, 11))):
                    hs, _, _ = transfer(rows, w, q, pairs, signed, eps, rem)
                    require(all(hs), "three-coordinate empirical table")
                    checked += 1
    return checked


def audit(log_path):
    source_path = Path(__file__).with_name("EmpiricalMomentTransfer.lean")
    source = source_path.read_text()
    forbidden = r"\b(sorry|admit|axiom|unsafe|native_decide|run_tac|run_elab|extern|implemented_by|elab|macro)\b"
    require(re.search(forbidden, source) is None, "proof escape in source")
    require(re.findall(r"^import (.+)$", source, re.M) == ["Lean"], "unexpected import")
    expected = {
        "signed_reference_covariance_cons",
        "signed_reference_covariance_eq_diagonal_add_twice_upper",
        "signedUpperTriangle_nonpos",
        "signed_reference_covariance_le_diagonalBudget",
        "empirical_centered_second_moment_le_of_tail_rows",
        "first_moment_expansion", "second_moment_expansion",
        "centered_second_moment_identity", "signed_reference_covariance_eq",
        "weighted_first_moment_lower", "weighted_second_moment_upper",
        "empirical_centered_second_moment_le_precise",
        "empirical_centered_second_moment_le",
        "empirical_centered_second_moment_le_of_signed_reference",
    }
    printed = re.findall(r"^#print axioms (\w+)$", source, re.M)
    require(len(printed) == len(expected) and set(printed) == expected, "audit coverage")
    log = Path(log_path).read_text()
    prefix = r"'Erdos460\.EmpiricalMomentTransfer\.(\w+)' "
    entries = re.findall(prefix + r"depends on axioms: \[([^\]]*)\]", log)
    independent = re.findall(prefix + r"does not depend on any axioms", log)
    entries.extend((name, "") for name in independent)
    require(len(entries) == len(expected) and {n for n, _ in entries} == expected,
            "missing or repeated transitive axiom report")
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for name, raw in entries:
        used = {x.strip() for x in raw.split(",") if x.strip()}
        require(used <= allowed, name + ": unexpected axioms " + repr(used - allowed))
    print("AXIOM AUDIT:", len(expected), "exports; standard axioms only")
    print("SOURCE SHA256:", hashlib.sha256(source_path.read_bytes()).hexdigest())


if __name__ == "__main__":
    if len(sys.argv) == 2:
        audit(sys.argv[1])
    else:
        require(len(sys.argv) == 1, "usage: check.py [axiom-log]")
    print("PASS:", controls(), "exact rational transfer cases; 7 named controls")
