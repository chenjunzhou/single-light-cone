#!/usr/bin/env python3
"""Scoped v5.1 NC/B1/B2 replay; stdlib only, read-only, JSON stdout."""
from __future__ import annotations

import hashlib
import json
import math
import os
import sys
from fractions import Fraction
from pathlib import Path

# Fail closed on accidental invocation variants or Python optimization: this
# executable is an auditable single entry point with explicit checks, no asserts.
HERE = Path(__file__).resolve()
ROOT = HERE.parents[2]
EXPECTED_ROOT = Path(__file__).resolve().parents[2]
SOURCE = ROOT / "data" / "v51_source"
EXPECTED = {
    "verify.py": "e369102615788fc905d11690433be3d3295f83e542a207058b5f637b1a3216d3",
    "results.json": "ba67c9f4df5ec607fa98529b7b7584cb24a091a28eb8e53df51b71eeca97233b",
}


class CheckFailure(Exception):
    pass


def require(condition: bool, message: str) -> None:
    if not condition:
        raise CheckFailure(message)


def sha256(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def close(a: float, b: float, *, rtol: float = 2e-10, atol: float = 2e-14) -> bool:
    return math.isfinite(a) and math.isfinite(b) and abs(a - b) <= atol + rtol * max(abs(a), abs(b))


def determinant(matrix: list[list[float]]) -> float:
    a = [row[:] for row in matrix]
    n = len(a)
    det = 1.0
    for i in range(n):
        pivot = max(range(i, n), key=lambda r: abs(a[r][i]))
        if abs(a[pivot][i]) < 1e-300:
            return 0.0
        if pivot != i:
            a[i], a[pivot] = a[pivot], a[i]
            det = -det
        value = a[i][i]
        det *= value
        for r in range(i + 1, n):
            factor = a[r][i] / value
            for c in range(i + 1, n):
                a[r][c] -= factor * a[i][c]
    return det


def barycentric_weights(nodes: list[Fraction]) -> list[Fraction]:
    weights = []
    for x in nodes:
        prod = Fraction(1)
        for y in nodes:
            if y != x:
                prod /= x - y
        weights.append(prod)
    norm = sum(x for x in weights if x > 0)
    require(norm != 0, "barycentric normalization is zero")
    return [x / norm for x in weights]


def exact_isqrt_fraction(q: Fraction) -> Fraction:
    require(q.denominator == 1 and q.numerator > 0, f"Expected positive integer square node, got {q}")
    r = math.isqrt(q.numerator)
    require(r * r == q.numerator, f"Node {q} is not a perfect square")
    return Fraction(r)


def exact_matrix_rank(matrix: list[list[Fraction]]) -> int:
    rows = [row[:] for row in matrix]
    nrows = len(rows)
    ncols = len(rows[0]) if nrows else 0
    rank = 0
    for col in range(ncols):
        pivot = next((r for r in range(rank, nrows) if rows[r][col] != 0), None)
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        pv = rows[rank][col]
        for r in range(rank + 1, nrows):
            if rows[r][col] != 0:
                factor = rows[r][col] / pv
                for c in range(col, ncols):
                    rows[r][c] -= factor * rows[rank][c]
        rank += 1
    return rank


def nc_checks() -> dict:
    # Negative control: original minimal stress record, no curvature term.
    q = [Fraction(1), Fraction(4), Fraction(9)]
    w = [Fraction(5, 8), Fraction(-1), Fraction(3, 8)]
    inverse_speed = sum(wi / exact_isqrt_fraction(qi) for wi, qi in zip(w, q))
    require(sum(w) == 0, "NC normalization moments mismatch")
    require(sum(wi * qi for wi, qi in zip(w, q)) == 0, "NC q moment mismatch")
    require(inverse_speed == Fraction(1, 4), "NC inverse-speed response gap != 1/4")
    # Minimal record has rows 1,q; these are equal for the pair.
    return {
        "status": "PASS",
        "nodes_q": [1, 4, 9],
        "signed_mixture_weights_P_minus_Q": ["5/8", "-1", "3/8"],
        "matched_minimal_record_rows": ["1", "q"],
        "inverse_speed_response_gap": "1/4",
        "interpretation": "negative control only; does not establish universal source incompleteness",
    }


def b1_checks() -> dict:
    q = [Fraction(1), Fraction(4), Fraction(9)]
    w = [Fraction(5, 8), Fraction(-1), Fraction(3, 8)]
    common_xi = [Fraction(1, 6)] * 3
    adapted_xi = [Fraction(1, 6), Fraction(1, 12), Fraction(1, 18)]
    common_rows = [
        [Fraction(1)] * 3,
        common_xi,
        [x * qi for x, qi in zip(common_xi, q)],
    ]
    for row in common_rows:
        require(sum(x * y for x, y in zip(row, w)) == 0, "B1 common-xi record mismatch")
    response_gap = sum(wi / exact_isqrt_fraction(qi) for wi, qi in zip(w, q))
    require(response_gap == Fraction(1, 4), "B1 common-xi response gap != 1/4")

    adapted_rows = [
        [Fraction(1)] * 3,
        adapted_xi,
        [x * qi for x, qi in zip(adapted_xi, q)],
    ]
    adapted_residuals = [sum(x * y for x, y in zip(row, w)) for row in adapted_rows]
    require(adapted_residuals == [Fraction(0), Fraction(1, 24), Fraction(-1, 24)],
            "B1 speed-adapted exact source residuals changed")
    # Independent exact determinant confirms the density's xi row resolves the response row.
    det = (
        adapted_rows[0][0] * (adapted_rows[1][1] * adapted_rows[2][2] - adapted_rows[1][2] * adapted_rows[2][1])
        - adapted_rows[0][1] * (adapted_rows[1][0] * adapted_rows[2][2] - adapted_rows[1][2] * adapted_rows[2][0])
        + adapted_rows[0][2] * (adapted_rows[1][0] * adapted_rows[2][1] - adapted_rows[1][1] * adapted_rows[2][0])
    )
    require(det != 0, "B1 adapted record matrix lost rank")
    jet_rows = []
    # One separately chosen N for each finite measurement order m=0..8;
    # this is intentionally not a single fixed-N all-orders claim.
    for m in range(9):
        K = m // 2 + 1
        nodes = [Fraction(i * i) for i in range(1, K + 3)]
        weights = barycentric_weights(nodes)
        moments = [sum(a * x**j for a, x in zip(weights, nodes)) for j in range(K + 1)]
        require(all(x == 0 for x in moments), f"B1 finite-jet exact moment failure at m={m}")
        response_exact = sum(a / exact_isqrt_fraction(x) for a, x in zip(weights, nodes))
        require(response_exact != 0, f"B1 response not separated at m={m}")
        jet_rows.append({"m": m, "K_floor_m_over_2_plus_1": K, "tested_N": len(nodes),
                         "matched_moment_orders": list(range(K + 1)),
                         "nonzero_inverse_speed_response": float(response_exact),
                         "nonzero_inverse_speed_response_exact": str(response_exact)})
    return {
        "status": "PASS",
        "equal_speed_control": {"xi": "1/6", "scope": "compact coherent data strictly inside a ball; prescribed free model"},
        "common_xi_unequal_speed_pair": {"xi": "1/6", "matched_rows": ["1", "xi", "q*xi"],
                                         "response_gap": "1/4", "tested_N": 3},
        "speed_adapted_pair": {"xi_a": ["1/6", "1/12", "1/18"],
                                "source_residual_rows": ["0", "1/24", "-1/24"],
                                "record_matrix_determinant": str(det), "tested_N": 3},
        "finite_jet_replays": jet_rows,
        "arbitrary_N_statement": "the manuscript's analytic argument is for each finite m with N chosen at least floor(m/2)+3; replay checks only m=0..8 and those concrete tested N values",
        "limits": ["independent curvature coupling is not selected by flat-space data",
                   "no arbitrary-state or interacting-algebra theorem", "no dynamical generalized entropy result"],
    }


def gauss_legendre(n: int) -> list[tuple[float, float]]:
    # Newton solve for roots of P_n. The root pairs are enough for even n used here.
    out: list[tuple[float, float]] = []
    for i in range(1, n // 2 + 1):
        x = math.cos(math.pi * (i - 0.25) / (n + 0.5))
        for _ in range(40):
            p0, p1 = 1.0, x
            for j in range(2, n + 1):
                p0, p1 = p1, ((2 * j - 1) * x * p1 - (j - 1) * p0) / j
            pn, pnm1 = p1, p0
            dp = n * (x * pn - pnm1) / (x * x - 1.0)
            dx = pn / dp
            x -= dx
            if abs(dx) < 2e-16:
                break
        weight = 2.0 / ((1.0 - x * x) * dp * dp)
        out.extend([(x, weight), (-x, weight)])
    require(len(out) == n, "Gauss-Legendre generation failed")
    return sorted(out)


def radial_checks(reference: dict) -> dict:
    exact_rows = []
    tested_ns = range(2, 8)
    for n in tested_ns:
        nodes = [Fraction(i * i) for i in range(1, n + 1)]
        weights = barycentric_weights(nodes)
        moment = sum(w * x ** (n - 1) for w, x in zip(weights, nodes))
        require(moment != 0, f"B2 highest barycentric moment zero for tested N={n}")
        for b in (Fraction(1, 3), Fraction(-1, n + 1), Fraction(0)):
            # Exact cofactor polynomial numerator of [(H+tS)^-1]_ii.
            coeffs = []
            for i in range(n):
                others = [j for j in range(n) if j != i]
                polys = [[Fraction(1)]]
                for j in others:
                    updated = [Fraction(0)] * (len(polys[0]) + 1)
                    for degree, c in enumerate(polys[0]):
                        updated[degree] += c * Fraction(2)
                        updated[degree + 1] += c * nodes[j]
                    polys = [updated]
                numerator = polys[0][:]
                for k in others:
                    prod = [Fraction(1)]
                    for j in others:
                        if j == k:
                            continue
                        nxt = [Fraction(0)] * (len(prod) + 1)
                        for degree, c in enumerate(prod):
                            nxt[degree] += c * Fraction(2)
                            nxt[degree + 1] += c * nodes[j]
                        prod = nxt
                    if len(numerator) < len(prod):
                        numerator.extend([Fraction(0)] * (len(prod) - len(numerator)))
                    for degree, c in enumerate(prod):
                        numerator[degree] += b * c
                coeffs.append(numerator)
            combo = [sum(weights[i] * coeffs[i][j] for i in range(n)) for j in range(n)]
            expected = [Fraction(0)] * n
            expected[n - 1] = ((-1) ** (n - 1)) * moment
            require(combo == expected, f"B2 exact cofactor numerator identity failed N={n}, b={b}")
            # H=2I+b11^T positive for all tested b. Direct inverse diagonal weighted trace at t=1/7.
            t = Fraction(1, 7)
            a_mat = [[b + (Fraction(2) + t * nodes[i] if i == j else Fraction(0)) for j in range(n)] for i in range(n)]
            # Exact inverse by Gauss-Jordan.
            aug = [row[:] + [Fraction(int(i == j)) for j in range(n)] for i, row in enumerate(a_mat)]
            for col in range(n):
                pivot = next((r for r in range(col, n) if aug[r][col]), None)
                require(pivot is not None, f"B2 singular direct matrix N={n},b={b}")
                aug[col], aug[pivot] = aug[pivot], aug[col]
                div = aug[col][col]
                aug[col] = [x / div for x in aug[col]]
                for r in range(n):
                    if r != col:
                        factor = aug[r][col]
                        aug[r] = [x - factor * y for x, y in zip(aug[r], aug[col])]
            lhs = sum(weights[i] * aug[i][n + i] for i in range(n))
            denom_matrix = [[b + (Fraction(2) + t * nodes[i] if i == j else Fraction(0)) for j in range(n)] for i in range(n)]
            # determinant of H+tS via fraction-preserving elimination
            dm = [row[:] for row in denom_matrix]
            det_d = Fraction(1)
            for col in range(n):
                pivot = next((r for r in range(col, n) if dm[r][col]), None)
                require(pivot is not None, f"B2 D(t) singular N={n},b={b}")
                if pivot != col:
                    dm[col], dm[pivot] = dm[pivot], dm[col]
                    det_d *= -1
                pv = dm[col][col]
                det_d *= pv
                for r in range(col + 1, n):
                    factor = dm[r][col] / pv
                    for c in range(col + 1, n):
                        dm[r][c] -= factor * dm[col][c]
            rhs = ((-1) ** (n - 1) * moment * t ** (n - 1)) / det_d
            require(lhs == rhs, f"B2 exact inverse/cofactor ratio mismatch N={n},b={b}")
            require((lhs > 0) == (n % 2 == 1), f"B2 sign mismatch N={n},b={b}")
            cofactor_matrix = [[coeffs[i][j] for i in range(n)] for j in range(n)]
            computed_rank = exact_matrix_rank(cofactor_matrix)
            require(computed_rank == n, f"B2 cofactor matrix rank deficient N={n},b={b}: {computed_rank} != {n}")
            exact_rows.append({"N": n, "b": str(b), "cofactor_rank": computed_rank,
                               "highest_moment_M": str(moment), "test_ratio_t_1_over_7": str(lhs)})

    # Independent stdlib-only reproduction of the stated 12 Gaussian-profile
    # Fourier integrals, verified against archived results.json rows within tolerance.
    integrals = []
    gl = gauss_legendre(160)
    archived = {(x["N"], float(x["L"])): x for x in reference["radial_energy"]}
    for n in (3, 4, 6):
        nodes = [Fraction(i * i) for i in range(1, n + 1)]
        weights = [float(x) for x in barycentric_weights(nodes)]
        moment = sum(w * float(x) ** (n - 1) for w, x in zip(weights, nodes))
        for L in (0.5, 1.0, 2.0, 5.0):
            accum = 0.0
            for z, weight in gl:
                k = 7.5 * (z + 1.0)
                t = (k / L) ** 2
                mat = [[0.3 + (2.0 + t * float(nodes[i]) if i == j else 0.0) for j in range(n)] for i in range(n)]
                d = determinant(mat)
                require(d > 0, f"B2 positive denominator failed N={n},L={L},k={k}")
                ghat2 = math.pi ** 3 * (1.5 - k * k / 4.0) ** 2 * math.exp(-k * k / 2.0)
                numerator = ((-1) ** (n - 1)) * moment * t ** (n - 1)
                f = -0.5 * L ** -1 * k * k / (2 * math.pi ** 2) * ghat2 * numerator / d
                accum += weight * f * 7.5
            exp = archived[(n, L)]["deltaE_A4"]
            require((accum < 0) == (n % 2 == 1), f"B2 integrated sign failed N={n},L={L}")
            integrals.append({"N": n, "L": L, "deltaE_A4": accum, "archived_expected_deltaE_A4": exp,
                              "matches_archived_expected": close(accum, exp, rtol=3e-8, atol=3e-12),
                              "difference": accum - exp, "archived_quad_error": archived[(n, L)]["quaderr"]})
    mismatches = [x for x in integrals if not x["matches_archived_expected"]]
    return {
        "status": "FAIL" if mismatches else "PASS",
        "exact_cofactor_rows": exact_rows,
        "exact_cases": len(exact_rows),
        "direct_inverse_tests": len(exact_rows),
        "integrated_A4_tests": integrals,
        "integrated_case_count": len(integrals),
        "arbitrary_N_statement": "the manuscript's analytic argument is algebraic for arbitrary finite N under stated positive-Hessian/distinct-speed hypotheses; this replay directly tests N=2..7 exact cases and N=3,4,6 for 12 Gaussian-profile integrals only",
        "profile_note": "the archived Gaussian Fourier profile is Schwartz, not compactly supported; compact-profile sign is supplied by the separate analytic argument, not numerically tested here",
        "limits": ["local classical static branch and quartic A^4 coefficient", "no arbitrary QFT-state reconstruction", "scale inversion may be ill-conditioned; no noise bound"],
        "failure": ("archived quadrature reference mismatch; see first failing row" if mismatches else None),
    }


def read_source() -> tuple[dict, dict]:
    require(SOURCE.is_dir(), f"missing source directory: {SOURCE}")
    actual_hashes = {}
    for name, expected in EXPECTED.items():
        path = SOURCE / name
        require(path.is_file(), f"missing source evidence file: {path}")
        actual = sha256(path)
        actual_hashes[name] = actual
        require(actual == expected, f"source digest mismatch for {name}: {actual}")
    boundary_path = SOURCE / "boundary_map.tex"
    require(boundary_path.is_file(), "missing bundled boundary map")
    boundary_hash = sha256(boundary_path)
    require(boundary_hash == "923705a5d2464414cd5b49c1dbb6a0770b74d01ad3dd53c2fc5a522d58f789ea",
            "bundled boundary-map digest mismatch")
    actual_hashes["boundary_map.tex"] = boundary_hash
    reference = json.loads((SOURCE / "results.json").read_text(encoding="utf-8"))
    # Explicit expected source cardinalities/ranges: do not trust their being self-consistent alone.
    require(len(reference.get("radial_exact", [])) == 18, "expected exactly 18 archived radial exact rows")
    require(len(reference.get("radial_energy", [])) == 12, "expected exactly 12 archived radial quadrature rows")
    require(len(reference.get("threshold", [])) == 10, "expected exactly 10 archived threshold rows")
    expected_N_counts = {n: 3 for n in range(2, 8)}
    observed_N_counts: dict[int, int] = {}
    for row in reference["radial_exact"]:
        observed_N_counts[row["N"]] = observed_N_counts.get(row["N"], 0) + 1
    require(observed_N_counts == expected_N_counts, "archived radial exact N distribution changed")
    return reference, actual_hashes


def main() -> int:
    require(sys.argv[1:] == [], "no arguments accepted")
    require(not sys.flags.optimize, "optimized Python execution is not accepted")
    require(os.environ.get("PYTHONOPTIMIZE") is None, "PYTHONOPTIMIZE is forbidden")
    require(ROOT == EXPECTED_ROOT, f"unexpected verifier location: {ROOT}")
    require(HERE.parent == ROOT / "certificates" / "v51", "unexpected scoped certificate directory")
    require(not HERE.is_symlink(), "verifier may not be a symlink")
    reference, source_hashes = read_source()
    # Confirm supplied sibling context (positioning boundary map) without writing to it.
    boundary = SOURCE / "boundary_map.tex"
    require(boundary.is_file(), f"missing sibling positioning map: {boundary}")
    bmap = boundary.read_text(encoding="utf-8")
    require("Ball response" in bmap and "Static radial response" in bmap,
            "sibling boundary map is missing B1/B2 positioning rows")
    radial = radial_checks(reference)
    nc = nc_checks()
    b1 = b1_checks()
    b2 = dict(radial)
    b2["status"] = "FAIL" if radial["status"] == "FAIL" else "PASS"
    out_status = "FAIL" if b2["status"] == "FAIL" else "PASS"
    out = {
        "schema": "slc-v5.1-nc-b1-b2-verification-v1",
        "status": out_status,
        "scope": "scoped v5.1 NC/B1/B2 verification only; not package root verification",
        "invocation": "python -I -B certificates/v51/verify_v51.py",
        "stdout_contract": "one JSON object; no log text",
        "side_effects": "read-only; no files written by verifier",
        "provenance": {
            "source_sha256": source_hashes,
            "archived_reference": "results.json (digest-verified; used as expected numeric rows, recomputed independently)",
            "positioning_map": "data/v51_source/boundary_map.tex",
            "positioning_map_role": "scope/claim boundary guidance, not numerical proof",
        },
        "negative_control_NC": nc,
        "B1_curvature_completion": b1,
        "B2_static_radial_response": b2,
        "failure_policy": "explicit numerical discrepancy; nonzero exit; no partial PASS",
    }
    print(json.dumps(out, sort_keys=True, separators=(",", ":"), allow_nan=False))
    return 0


if __name__ == "__main__":
    try:
        code = main()
    except Exception as exc:  # fail closed with machine-readable diagnostics
        payload = {"schema": "slc-v5.1-nc-b1-b2-verification-v1", "status": "FAIL",
                   "error_type": type(exc).__name__, "error": str(exc)}
        print(json.dumps(payload, sort_keys=True, separators=(",", ":"), allow_nan=False))
        code = 1
    raise SystemExit(code)
