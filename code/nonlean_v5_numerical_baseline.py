#!/usr/bin/env python3
"""
Tier III Independent Fail-Closed Numerical & Model Verification Suite (v4.1)
for "Does Low-Energy Physics Force a Single Light Cone?" (Junzhou Chen)

Design rules (zero formula echo, fail-closed):
  - Checks the encoded RHS, Jacobian, and network dissipation, and replays
    concrete counterexamples (unconstrained
    initial-smallness RG counterexample, weak-bridge order-only network
    counterexample).
  - Checks the fixed point, Jacobian and linear Lyapunov equation for the
    encoded RHS, then reports 24 finite-time probes. Neither these checks
    nor the endpoint observations certify a nonlinear trapping region.
  - Audits conformal-bootstrap Table 2 inputs (Kos 2016; Chester 2020, 2021).
  - Runs finite-dimensional Donald-mixture convex-tangent entropy check.

Dependencies (replay): Python 3.14.5, NumPy 2.5.5, SciPy 1.18.1, SymPy 1.14.0,
mpmath 1.3.0. The tool checks these pins and fails on mismatch. Run with `python -I -B`;
optimized Python and effective PYTHONOPTIMIZE settings are rejected.
Default --output: data/verification_certificate_v41.json relative to the bundle root (the `data/` sibling directory).
A relative explicit --output PATH is relative to the current working directory.
A failed run does not publish or replace the destination; use a fresh path for
replay and check the exit status before reading the output.
"""
import argparse
from decimal import Decimal, localcontext
from hashlib import sha256
from importlib.metadata import version
import json
import math
from pathlib import Path
import os
import platform
import sys
import tempfile
import warnings

if sys.flags.optimize:
    raise SystemExit("Tier III verification requires non-optimized Python (no -O/-OO or PYTHONOPTIMIZE).")

import numpy as np
import scipy
from scipy import integrate, linalg

PINNED = {"numpy": "2.5.5", "scipy": "1.18.1", "sympy": "1.14.0", "mpmath": "1.3.0"}


def require(condition, name):
    if not bool(condition):
        raise RuntimeError(f"Tier III check failed: {name}")


def finite(value, name):
    arr = np.asarray(value)
    require(bool(np.all(np.isfinite(arr))), f"{name} finite")
    return value


def checked_quad(fn, a, b, epsabs=1e-12, epsrel=1e-12):
    result = integrate.quad(fn, a, b, epsabs=epsabs, epsrel=epsrel, full_output=True)
    require(len(result) == 3, f"quadrature failed on [{a}, {b}]: {result[3:]}")
    value, error, _ = result
    finite([value, error], "quadrature result and error estimate")
    require(error >= 0 and error <= max(epsabs, epsrel*abs(value)), f"quadrature error estimate {error}")
    return value


def checked_ode(rhs, horizon, initial, *, rtol, atol, name, event=None):
    initial = np.asarray(initial, dtype=float)
    finite(initial, f"{name} initial state")

    def finite_rhs(t, z):
        finite(z, f"{name} RHS input")
        return finite(rhs(t, z), f"{name} RHS")

    if event is not None:
        require(event(0.0, initial) > 0, f"{name} starts above the event level")
    sol = integrate.solve_ivp(finite_rhs, (0.0, horizon), initial,
                              method="Radau", rtol=rtol, atol=atol, events=event)
    require(sol.success is True and sol.status in (0, 1), f"{name} solver failed: {sol.message}")
    t, y = finite(sol.t, f"{name} times"), finite(sol.y, f"{name} states")
    require(t.ndim == 1 and len(t) >= 2 and y.shape == (len(initial), len(t)),
            f"{name} incomplete trajectory")
    require(t[0] == 0.0 and np.all(np.diff(t) > 0) and t[-1] <= horizon
            and np.array_equal(y[:, 0], initial), f"{name} inconsistent trajectory")
    if event is None:
        require(sol.status == 0 and t[-1] == horizon, f"{name} did not reach horizon")
    else:
        require(sol.t_events is not None and sol.y_events is not None
                and len(sol.t_events) == len(sol.y_events) == 1, f"{name} missing event channel")
        ts, ys = finite(sol.t_events[0], f"{name} event times"), finite(sol.y_events[0], f"{name} event states")
        if sol.status == 1:
            require(ts.shape == (1,) and ys.shape == (1, len(initial)), f"{name} missing terminal event")
            require(abs(ts[0] - t[-1]) <= 1e-10 and np.allclose(ys[0], y[:, -1], rtol=0, atol=1e-10),
                    f"{name} inconsistent terminal event")
            require(abs(event(ts[0], ys[0])) <= 1e-7, f"{name} event equation residual")
        else:
            require(ts.size == ys.size == 0 and t[-1] == horizon and event(t[-1], y[:, -1]) > 0,
                    f"{name} incomplete or inconsistent no-event endpoint")
    return sol


def verify_pillar1_kinematics_qca(check):
    # 1. Finite-word elliptic boost reversal (c1=1, c2=2, eta=1, 4 alternating pairs)
    def B(c, eta):
        return np.array([[math.cosh(eta), math.sinh(eta) / c],
                         [c * math.sinh(eta), math.cosh(eta)]], dtype=float)
    M = B(1.0, 1.0) @ B(2.0, -1.0)
    tr_M = float(np.trace(M))
    check(-2.0 < tr_M < 2.0, "elliptic pair trace")
    M4_t0 = float((np.linalg.matrix_power(M, 4) @ np.array([1.0, 0.0]))[0])
    check(M4_t0 < 0.0, "alternating word time reversal")

    # 2. Open-chain strictly unitary reflecting-boundary dual-speed Dirac QCA
    L_sites, x0, vA, vB, g_val = 51, 25, 1, 2, 0.20
    dim = 4 * L_sites
    S_mat = np.zeros((dim, dim), dtype=np.complex128)
    for x in range(L_sites):
        if x - vA >= 0:
            S_mat[4 * (x - vA) + 0, 4 * x + 0] = 1.0
        else:
            S_mat[4 * (vA - 1 - x) + 1, 4 * x + 0] = 1.0
        if x + vA < L_sites:
            S_mat[4 * (x + vA) + 1, 4 * x + 1] = 1.0
        else:
            S_mat[4 * (2 * L_sites - 1 - x - vA) + 0, 4 * x + 1] = 1.0
        if x - vB >= 0:
            S_mat[4 * (x - vB) + 2, 4 * x + 2] = 1.0
        else:
            S_mat[4 * (vB - 1 - x) + 3, 4 * x + 2] = 1.0
        if x + vB < L_sites:
            S_mat[4 * (x + vB) + 3, 4 * x + 3] = 1.0
        else:
            S_mat[4 * (2 * L_sites - 1 - x - vB) + 2, 4 * x + 3] = 1.0
    check(np.linalg.norm(S_mat.conj().T @ S_mat - np.eye(dim)) < 1e-12, "QCA reflecting shift unitarity")

    theta = 0.25
    c_coin = np.array([[math.cos(theta), 1j * math.sin(theta)],
                       [1j * math.sin(theta), math.cos(theta)]], dtype=np.complex128)
    C_diag = np.block([[c_coin, np.zeros((2, 2))], [np.zeros((2, 2)), c_coin]])
    cg, sg = math.cos(g_val), math.sin(g_val)
    M_ab = np.array([
        [cg, 0, 1j * sg, 0],
        [0, cg, 0, 1j * sg],
        [1j * sg, 0, cg, 0],
        [0, 1j * sg, 0, cg],
    ], dtype=np.complex128)
    U = S_mat @ np.kron(np.eye(L_sites, dtype=np.complex128), M_ab @ C_diag)
    check(np.linalg.norm(U.conj().T @ U - np.eye(dim)) < 1e-12, "QCA step unitarity")
    U4 = np.linalg.matrix_power(U, 4)

    # Check: dx = 7 is OUTSIDE bare A-cone (4) and STRICTLY INSIDE outer B-cone (8), and dx = 9 is strictly 0!
    block_7 = U4[4 * (x0 + 7):4 * (x0 + 7) + 2, 4 * x0:4 * x0 + 2]
    block_9 = U4[4 * (x0 + 9):4 * (x0 + 9) + 2, 4 * x0:4 * x0 + 2]
    leak_7 = float(np.linalg.norm(block_7, ord=2))
    leak_9 = float(np.linalg.norm(block_9, ord=2))
    check(abs(leak_7 - 0.03448469) < 1e-6, "QCA inner-cone leakage benchmark")
    check(leak_9 < 1e-14, "QCA outer-cone support benchmark")  # finite-chain encoded support check

    # Distinct one-way and two-way Tolman inversion thresholds
    cA, v_sig, v_obs = 1.0, 7.0 / 4.0, 0.90
    v_oneway = cA**2 / v_sig
    v_twoway = 2.0 * cA**2 * v_sig / (cA**2 + v_sig**2)
    t_return_over_L = -(cA**2 * v_obs - 2.0 * cA**2 * v_sig + v_obs * v_sig**2) / (cA**2 * (v_obs - v_sig)**2)
    check(abs(v_oneway - 4.0 / 7.0) < 1e-12, "Tolman one-way threshold")
    check(abs(v_twoway - 56.0 / 65.0) < 1e-12, "Tolman two-way threshold")
    check(v_oneway < v_twoway < v_obs < cA, "Tolman threshold ordering")
    check(abs(t_return_over_L - (-125.0 / 578.0)) < 1e-12, "Tolman return time")

    return {
        "elliptic_trace_r2_eta1": round(tr_M, 12),
        "M4_t0_r2_eta1": round(M4_t0, 12),
        "qca_A_to_A_dx7_dt4_g020": round(leak_7, 6),
        "qca_A_to_A_dx9_outside_B_cone": round(leak_9, 15),
        "tolman_oneway_threshold": round(v_oneway, 6),
        "tolman_twoway_threshold": round(v_twoway, 6),
        "tolman_t_return_over_L_v090": round(t_return_over_L, 6),
    }


def verify_pillar2_rg_exposure_and_crossover(check):
    # 1. Exact counterexample to unconstrained initial-smallness hypothesis
    I_ce = checked_quad(lambda g: 10.0 * g, 0.01, 0.1)
    rho_inf_ce = 1.5 ** math.exp(-I_ce)
    check(abs(I_ce - 0.0495) < 1e-14 and rho_inf_ce > 1.47, "RG counterexample quadrature and limiting speed")
    # Also check by direct ODE integration
    sol_ce = checked_ode(
        lambda l, y: np.array([-y[0] * (y[1]**2) * (1.0 - 10.0 * y[1]), y[1] * (0.1 - y[1])]),
        400.0, [math.log(1.5), 0.01], rtol=1e-11, atol=1e-13, name="RG counterexample",
    )
    check(abs(sol_ce.y[1, -1] - 0.1) < 1e-10, "RG counterexample endpoint coupling")
    rho_endpoint = float(finite(math.exp(sol_ce.y[0, -1]), "RG counterexample endpoint speed"))
    rho_residual = abs(rho_endpoint - rho_inf_ce)
    check(rho_residual < 1e-8, "RG counterexample trajectory endpoint residual")

    # 2. Generalized marginal exposure criterion for (m, p) in {(2,2), (3,2), (4,2), (3,4)}
    gen_checks = {}
    for m, p in ((2, 2), (3, 2), (4, 2), (3, 4)):
        ell, g0, B = 1e6, 0.1, 1.0
        g_end = (g0**(1 - m) + (m - 1) * B * ell) ** (-1.0 / (m - 1))
        I_analytic = math.log(g0 / g_end) / B if p == m - 1 else (g0**(p - m + 1) - g_end**(p - m + 1)) / (B * (p - m + 1))
        I_num = checked_quad(
            lambda x: math.exp(x) * (g0**(1 - m) + (m - 1) * B * (math.exp(x) - 1.0)) ** (-p / (m - 1)),
            0.0, math.log1p(ell), epsabs=1e-11, epsrel=1e-11,
        )
        check(abs(I_num - I_analytic) < 1e-8 * max(1.0, I_analytic), f"marginal exposure residual m={m},p={p}")
        gen_checks[f"m={m},p={p}"] = {"I_num": round(I_num, 6), "finite_limit": bool(p > m - 1)}

    # 3. Noncommuting near-marginal crossover limit (m=2, p=2, ell = tau / a^2, a -> 0+)
    B, g0, alpha, tau = 1.0, 0.08, 0.25, 1.0
    target = math.exp(-alpha * (g0 / B + tau / B**2))
    crossover = []
    for a in (0.02, 0.01, 0.005, 0.001, 0.0001):
        ell = tau / (a**2)
        h = a * ell
        logden = h + math.log(B * g0 / a + (1.0 - B * g0 / a) * math.exp(-h))
        g_val = a / (B * (1.0 + (a / (B * g0) - 1.0) * math.exp(-h)))
        I_val = (a * logden / B + g0 - g_val) / B
        u_ratio = math.exp(-alpha * I_val)
        finite([logden, g_val, I_val, u_ratio], "crossover quantities")
        err = abs(u_ratio - target)
        crossover.append({"a": a, "u_ratio": round(u_ratio, 8), "error": round(err, 8)})
    check(crossover[-1]["error"] < 2e-4, "crossover limit residual")

    # 4. Benchmark two-coupling flow analytic endpoint at delta = 0 (Fig. 2)
    alpha1, B0, rho0, bench_g0 = 0.25, 1.0, 2.0, 0.08
    A_fn = lambda r: 0.5 * alpha1 * (r - 1.0 / r)
    B_fn = lambda r: B0 * (1.0 + 0.15 * (math.log(r)**2))

    def endpoint_equation(r):
        return checked_quad(lambda x: B_fn(x) / (x * A_fn(x)), r, rho0) - bench_g0

    lo, hi = 1.01, rho0
    check(endpoint_equation(lo) > 0 > endpoint_equation(hi), "RG benchmark root bracket")
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        if endpoint_equation(mid) > 0:
            lo = mid
        else:
            hi = mid
    rho_inf_bench = 0.5 * (lo + hi)
    bench_residual = abs(endpoint_equation(rho_inf_bench))
    check(lo <= rho_inf_bench <= hi and hi - lo < 1e-12 and bench_residual < 1e-12,
            "RG benchmark endpoint residual")

    return {
        "counterexample_I_eff": round(I_ce, 6),
        "counterexample_rho_inf": round(rho_inf_ce, 6),
        "counterexample_ode_endpoint_rho": rho_endpoint,
        "counterexample_ode_rho_residual": rho_residual,
        "counterexample_ode_g_endpoint_residual": abs(float(sol_ce.y[1, -1]) - 0.1),
        "generalized_marginal_exposure": gen_checks,
        "crossover_limit_target": round(target, 8),
        "crossover_a_1e-4_error": crossover[-1]["error"],
        "benchmark_rho_inf_delta0": rho_inf_bench,
        "benchmark_endpoint_residual": bench_residual,
    }


def verify_pillar3_network_gny_and_bootstrap(check):
    # 1. Direct-RHS network dissipation test on a fixed seeded ensemble of connected symmetric graphs
    rng = np.random.default_rng(42)
    ratios = []
    for _ in range(100):
        n = int(rng.integers(2, 9))
        x = rng.normal(size=n)
        x -= x.mean()
        D2 = float(x @ x)
        W = rng.uniform(0.1, 2.0, size=(n, n))
        W = 0.5 * (W + W.T)
        np.fill_diagonal(W, 0.0)
        diff = x[:, None] - x[None, :]
        # Direct RHS: x'_a = -(4/3) sum_b W_{ab} tanh((x_a - x_b)/2)
        rhs = -(4.0 / 3.0) * np.sum(W * np.tanh(0.5 * diff), axis=1)
        diss_direct = float(-x @ rhs)
        diss_edges = float((4.0 / 3.0) * np.sum(np.triu(W * diff * np.tanh(0.5 * diff), 1)))
        check(abs(diss_direct - diss_edges) < 1e-12 * max(1.0, diss_direct), "network dissipation identity")
        M = float(np.ptp(x))
        lam2 = float(np.linalg.eigvalsh(np.diag(W.sum(axis=1)) - W)[1])
        check(M > 0 and lam2 > 0 and D2 > 0, "nondegenerate connected network")
        lb = (4.0 / 3.0) * (math.tanh(0.5 * M) / M) * lam2 * D2
        check(diss_direct + 1e-12 >= lb, "network spectral lower bound")
        ratios.append(float(finite(diss_direct / lb, "network dissipation ratio")))

    # 2. Weak-bridge order-only counterexample: 3 nodes, W12 = g^2, W23 = g^4, W13 = 0
    # Exact asymptotics: lambda_2(W) = (3/2) g^4 + O(g^6) << g^3 as g -> 0
    g_wb = 0.01
    W_wb = np.array([[0.0, g_wb**2, 0.0], [g_wb**2, 0.0, g_wb**4], [0.0, g_wb**4, 0.0]])
    lam2_wb = float(np.linalg.eigvalsh(np.diag(W_wb.sum(axis=1)) - W_wb)[1])
    check(abs(lam2_wb / (g_wb**4) - 1.5) < 1e-3 and lam2_wb < 0.02 * g_wb**3, "weak-bridge counterexample")

    # 3. Encoded GNY RHS, linearization and finite-time probes
    def rhs_xy(z, dynamic=True):
        y1, y2, u1, u2, w, L1, L2 = z
        r1, r2 = np.exp(L1), np.exp(L2)
        it = lambda r: 2.0 / (r * (r + 1.0)**2)
        ix = lambda r: 2.0 * (2.0 * r + 1.0) / (3.0 * r * (r + 1.0)**2)
        ig = lambda r: 2.0 / (r * (r + 1.0))
        B12 = 1.0 / np.cosh(0.5 * (L2 - L1))
        dc1, dc2 = y1 * (r1**-2 - 1.0), y2 * (r2**-2 - 1.0)
        dv = (ix(r1) - it(r1)) * y1 + (ix(r2) - it(r2)) * y2
        if not dynamic:
            dc1 = dc2 = dv = 0.0
        ep = it(r1) * y1 + it(r2) * y2
        v = 2.0 * (y1 * ig(r1) - y2 * ig(r2))
        return np.array([
            y1 * (1.0 - 2.0 * y1 - 2.0 * ep - v - 3.0 * dv),
            y2 * (1.0 - 2.0 * y2 - 2.0 * ep + v - 3.0 * dv),
            u1 * (1.0 - 4.0 * y1 - 3.0 * dc1) - 1.5 * u1**2 - w**2 / 6.0 + 24.0 * r1**-3 * y1**2,
            u2 * (1.0 - 4.0 * y2 - 3.0 * dc2) - 1.5 * u2**2 - w**2 / 6.0 + 24.0 * r2**-3 * y2**2,
            w * (1.0 - 2.0 * y1 - 2.0 * y2 - 1.5 * (dc1 + dc2)) - 0.5 * (u1 + u2) * w - (2.0 / 3.0) * B12 * w**2 + 24.0 * (r1 * r2)**-1.5 * y1 * y2,
            dc1 - dv,
            dc2 - dv,
        ])

    z_fp = np.array([0.25, 0.25, math.sqrt(0.9), math.sqrt(0.9), math.sqrt(0.9), 0.0, 0.0])
    fp_residual = float(np.linalg.norm(rhs_xy(z_fp), ord=np.inf))
    check(fp_residual < 1e-14, "GNY fixed-point residual")
    eye = np.eye(7)
    h = 1e-25
    J = finite(np.column_stack([np.imag(rhs_xy(z_fp + 1j*h*e)) / h for e in eye]), "GNY Jacobian")
    eigs = finite(np.linalg.eigvals(J), "GNY Jacobian spectrum")
    expected = np.sort([-math.sqrt(10), -9 / math.sqrt(10), -6 / math.sqrt(10), -1.5, -1.0, -2.0 / 3.0, -0.5])
    check(np.max(np.abs(eigs.imag)) < 1e-11 and np.allclose(np.sort(eigs.real), expected, rtol=0, atol=1e-11),
            "GNY Jacobian spectrum (real and imaginary parts)")

    # Linearized Lyapunov diagnostic only. No random remainder bound or radius.
    P = finite(linalg.solve_continuous_lyapunov(J.T, -eye), "Lyapunov matrix")
    check(np.allclose(P, P.T, rtol=0, atol=1e-12), "Lyapunov symmetry residual")
    eigs_P = finite(np.linalg.eigvalsh(P), "Lyapunov matrix eigenvalues")
    check(eigs_P[0] > 0.12, "Lyapunov matrix positive definite")
    lyap_residual = float(np.linalg.norm(J.T @ P + P @ J + eye, ord=np.inf))
    check(lyap_residual < 1e-10, "Lyapunov equation residual")

    horizon, close_tol = 100.0, 1e-6
    event_label = "NEGATIVE_QUARTIC_EVENT_OBSERVED"
    close_label = "FINITE_ENDPOINT_NEAR_FIXED_POINT"
    other_label = "FINITE_ENDPOINT_NO_EVENT_OBSERVED"

    def event(t, z):
        return min(z[2], z[3]) + 5.0
    event.terminal = True
    event.direction = -1

    def shoot(L1, L2, dynamic):
        r1, r2 = math.exp(L1), math.exp(L2)
        initial = [0.25, 0.25, 0.3 / r1**3, 0.3 / r2**3, 2.5 / (r1 * r2)**1.5, L1, L2]
        return checked_ode(lambda t, z: rhs_xy(z, dynamic), horizon, initial,
                           rtol=1e-9, atol=1e-11, name=f"GNY L1={L1}, L2={L2}, dynamic={dynamic}", event=event)

    probes = []
    for rho_g in (2.45, 2.8, 3.1, 3.35):
        for split in (0.0, 0.025, 0.075):
            L0 = -math.log(rho_g)
            for dyn in (False, True):
                sol = shoot(L0 + split, L0 - split, dyn)
                endpoint = sol.y[:, -1]
                distance = float(finite(np.linalg.norm(endpoint - z_fp, ord=np.inf), "GNY endpoint distance"))
                label = event_label if sol.status == 1 else close_label if distance <= close_tol else other_label
                probes.append({"rho_geom": rho_g, "split": split, "dynamic": dyn,
                               "label": label, "endpoint_time": float(sol.t[-1]),
                               "endpoint": endpoint.tolist(), "distance_to_fp_inf": distance})

    # Expected outcomes for the finite grid in rho, split, then frozen/dynamic order.
    expected_pairs = [(other_label, close_label), (other_label, close_label), (event_label, close_label),
                      *[(event_label, close_label)]*3,
                      (event_label, close_label), (event_label, close_label), (event_label, event_label),
                      *[(event_label, event_label)]*3]
    keys = {(p["rho_geom"], p["split"], p["dynamic"]) for p in probes}
    check(len(probes) == len(keys) == 24, "GNY complete 24-probe inventory")
    check([p["label"] for p in probes] == [label for pair in expected_pairs for label in pair],
            "GNY finite-grid probe outcomes")

    # Bisection locates one observed outcome transition on the symmetric slice.
    # It does not establish monotonicity, a unique threshold, or a separatrix.
    brackets = {}
    for name, dyn in (("frozen", False), ("dynamical", True)):
        lo, hi = -2.0, 0.0
        low_sol, high_sol = shoot(lo, lo, dyn), shoot(hi, hi, dyn)
        check(low_sol.status == 1 and high_sol.status == 0,
                f"GNY symmetric outcome bracket: {name}")
        for _ in range(30):
            mid = 0.5 * (lo + hi)
            if shoot(mid, mid, dyn).status == 0:
                hi = mid
            else:
                lo = mid
        check(0 < hi - lo < 2e-9, f"GNY final symmetric bracket width: {name}")
        check(shoot(lo, lo, dyn).status == 1 and shoot(hi, hi, dyn).status == 0,
              f"GNY final endpoint outcomes: {name}")
        brackets[name] = {"rho_low_no_event": math.exp(-hi), "rho_high_event": math.exp(-lo)}

    return {
        "network_100_graphs_min_ratio": round(min(ratios), 6),
        "weak_bridge_lambda2_g01": float(f"{lam2_wb:.6e}"),
        "gny_linearization": {"fixed_point_residual_inf": fp_residual,
                              "jacobian_eigenvalues": np.sort(eigs.real).tolist(),
                              "lyapunov_P_min_eig": float(eigs_P[0]),
                              "lyapunov_residual_inf": lyap_residual},
        "gny_probe_protocol": {"horizon": horizon, "method": "Radau", "rtol": 1e-9, "atol": 1e-11,
                               "bare_quartics_in_vF_cubed": [0.3, 0.3, 2.5],
                               "state_order": ["y1", "y2", "u1", "u2", "w", "L1", "L2"],
                               "terminal_event": "downward crossing of min(u1,u2) = -5",
                               "near_fp_inf_norm_cutoff": close_tol,
                               "cutoff_scope": "Endpoint comparator only, not a trapping radius."},
        "gny_symmetric_finite_outcome_brackets": brackets,
        "gny_24_asymmetric_probes": probes,
        "table2_bootstrap": verify_bootstrap(check),
    }


def verify_bootstrap(check):
    # Offline transcription from versioned primary PDFs, not from the manuscript table.
    # Audit procedure used: download the versioned arXiv PDF, verify its SHA-256,
    # extract using pdftotext -layout, then inspect the named equation/table;
    # source decimal precision is retained verbatim below.
    sources = {
        "Ising": {
            "pdf": "https://arxiv.org/pdf/1603.04436v1",
            "sha256": "00e2e239559a9a357aa98efb5d47f0605badaf36fce893779504bd2f5678b562",
            "location": "Kos et al., sec. 3, eqs. (3.2) and (3.5)",
            "dimension": "1.412625", "dimension_half_width": "0.000010",
            "ope": "1.532435", "ope_quoted_uncertainty": "0.000019", "ope_sampled": False,
        },
        "O2": {
            "pdf": "https://arxiv.org/pdf/1912.03324v2",
            "sha256": "95208a81928d35d2aa1f9c86adba28dc58520599c2342ae54a5b450352a8d060",
            "location": "Chester et al., Table 1 and eq. (41) (dimension); Table 1 (OPE)",
            "dimension": "1.51136", "dimension_half_width": "0.00022",
            "ope": "0.830914", "ope_quoted_uncertainty": "0.000032", "ope_sampled": True,
        },
        "O3": {
            "pdf": "https://arxiv.org/pdf/2011.14647v2",
            "sha256": "478d701d2e993adee8003761218052180e0fac2b19ed12d4aee133512e0d9880",
            "location": "Chester et al., Table 1 and eq. (22) (dimension, not sampled eq. (20)); Table 1 (OPE)",
            "dimension": "1.59488", "dimension_half_width": "0.00081",
            "ope": "0.5055", "ope_quoted_uncertainty": "0.0011", "ope_sampled": True,
        },
    }
    rows = {}
    for label, a, b, delta_ref, width_ref, ope_ref, sign in (
        ("Ising x O(2)", "Ising", "O2", "-0.076015", "0.000230", "1.273321695590", "RELEVANT"),
        ("Ising x O(3)", "Ising", "O3", "0.007505", "0.000820", "0.7746458925", "IRRELEVANT"),
        ("O(2) x O(2)", "O2", "O2", "0.02272", "0.00044", "0.690418075396", "IRRELEVANT"),
    ):
        sa, sb = sources[a], sources[b]
        total = Decimal(sa["dimension"]) + Decimal(sb["dimension"])
        delta = total - 3
        width = Decimal(sa["dimension_half_width"]) + Decimal(sb["dimension_half_width"])
        ope = abs(Decimal(sa["ope"]) * Decimal(sb["ope"]))
        check((delta, width, ope) == tuple(map(Decimal, (delta_ref, width_ref, ope_ref))), f"bootstrap arithmetic {label}")
        low, high = delta - width, delta + width
        relevance = "RELEVANT" if high < 0 else "IRRELEVANT" if low > 0 else "UNDECIDED"
        check(relevance == sign, f"bootstrap interval sign {label}")
        rows[label] = {"dimension_sum": str(total), "delta": str(delta), "summed_source_quoted_uncertainty": str(width),
                       "quoted_error_band": [str(low), str(high)], "linearized_sign_from_quoted_band": relevance,
                       "ope_product": str(ope)}
    return {
        "sources": sources,
        "dimension_uncertainty_rule": "For this arithmetic audit, add the source-reported parenthetical uncertainty magnitudes (not independent Gaussian errors). The resulting bands are bookkeeping bands, not newly constructed confidence intervals. For O(2) x O(2), the two layers use the identical estimate (correlation +1), so the width is twice the single O(2) quoted uncertainty: 0.00044, not 0.00031. If denoted sigma, the propagated width is 2*sigma_O2, not a new confidence level.",
        "ope_scope": "Products of quoted central values only, not OPE interval estimates or predictions of coupled fixed points. Starred source uncertainties are sampling-based; extra product digits are arithmetic, not physical precision.",
        "rows": rows,
    }



def verify_pillar4_donald_mixture_sanity(check):
    # Finite-dimensional sanity test of Donald-mixture convex tangent (not a replacement for Type-III AQFT proof)
    rho0 = np.diag([0.7, 0.2, 0.1])
    U = np.array([[0.0, 1.0, 0.0], [1.0, 0.0, 0.0], [0.0, 0.0, 1.0]])
    sig = U @ rho0 @ U.T
    K = -linalg.logm(rho0)
    E = float(np.real(np.trace((sig - rho0) @ K)))
    S_vn = lambda a: -float(np.real(np.trace(a @ linalg.logm(a))))
    S0 = S_vn(rho0)
    rows = []
    for p in (1e-1, 1e-2, 1e-3, 1e-4):
        mix = (1.0 - p) * rho0 + p * sig
        dS = S_vn(mix) - S0
        s_rel = p * E - dS
        check(s_rel >= -1e-12, "finite-dimensional entropy tangent")
        rows.append({
            "p": p, "dS_over_p": round(dS / p, 8),
            "E": round(E, 8), "S_rel_over_p": round(s_rel / p, 8),
        })
    check(rows[-1]["S_rel_over_p"] < 1e-4, "finite-dimensional entropy tangent convergence")
    return {"modular_energy_E": round(E, 8), "convergence": rows}


def build_report():
    observed = {name: version(name) for name in PINNED}
    require(platform.python_version() == "3.14.5" and observed == PINNED
            and np.__version__ == PINNED["numpy"] and scipy.__version__ == PINNED["scipy"],
            f"replay requires Python 3.14.5 and {PINNED}; got Python {platform.python_version()} and {observed}")
    report = {
        "schema": "v41-verification-certificate/2",
        "tier": "III_scoped_encoded_numerical_checks_v4.1",
        "runtime": {"python": platform.python_version(), "implementation": platform.python_implementation(),
                    "system": platform.system(), "machine": platform.machine(), **observed},
        "generator_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
        "symbolic_verifier_sha256": sha256((Path(__file__).resolve().parents[1] / "certificates" / "sympy" / "verify_symbolic_v41.py").read_bytes()).hexdigest(),
        "reproducibility": {
            "default_output": "data/verification_certificate_v41.json (relative to bundle root)",
            "numerical_replay": "python -I -B code/verify_paper_claims_v41.py --output PATH",
            "symbolic_replay": "python -I -B certificates/sympy/verify_symbolic_v41.py",
            "network_seed": 42,
            "network_sampling_scope": "100 fixed-seed random connected weighted graphs; diagnostic ensemble, not universal proof.",
            "comparison": {"exact": "check inventory, labels, grid and bootstrap decimal strings",
                           "ODE_endpoints_and_event_times": {"rtol": 1e-6, "atol": 1e-8},
                           "symmetric_finite_outcome_bracket_rho": {"rtol": 0, "atol": 1e-5},
                           "other_computed_values": {"rtol": 1e-7, "atol": 1e-8},
                           "residuals": "Check against each source-code acceptance threshold, not recorded roundoff. Ignore runtime and generator metadata when comparing numerical results."},
        },
        "scope": {"all_passed_means": "all enumerated encoded checks and residuals passed; this is not a proof of the manuscript's general claims",
                  "gny_probe_scope": "24 finite-time probes on one grid; neither endpoint proximity nor an observed event certifies asymptotic behavior",
                  "gny_linearization_scope": "linearized equation only; no uniform nonlinear bound or trapping radius tested",
                  "donald_scope": "finite-dimensional sanity test only; not a Type-III AQFT proof"},
    }
    # Count the scientific predicates actually executed, including loop bodies.
    # Each group has its own inventory gate; no skipped group defaults to PASS.
    groups = (
        ("pillar1_kinematics_qca", verify_pillar1_kinematics_qca, 10),
        ("pillar2_rg_exposure_and_crossover", verify_pillar2_rg_exposure_and_crossover, 10),
        ("pillar3_network_gny_and_bootstrap", verify_pillar3_network_gny_and_bootstrap, 320),
        ("pillar4_donald_mixture_sanity", verify_pillar4_donald_mixture_sanity, 5),
    )
    counts = {}
    with warnings.catch_warnings(), np.errstate(over="raise", invalid="raise", divide="raise"):
        warnings.simplefilter("error", RuntimeWarning)
        warnings.simplefilter("error", integrate.IntegrationWarning)
        for name, verify, expected_count in groups:
            passed = []

            def check(condition, label):
                require(condition, label)
                passed.append(label)

            result = verify(check)
            require(isinstance(result, dict) and bool(result) and expected_count > 0 and len(passed) == expected_count,
                    f"incomplete {name}: {len(passed)} of {expected_count} predicates")
            counts[name] = len(passed)
            report[name] = result
    require(len(counts) == 4, "required four numerical verification groups")
    report["checks_executed"] = counts
    report["all_passed"] = all(counts[name] == expected_count for name, _, expected_count in groups)
    require(report["all_passed"] is True, "numerical report completion gate")
    return report


def main(argv=None):
    default = Path(__file__).resolve().parents[1] / "data" / "verification_certificate_v41.json"
    parser = argparse.ArgumentParser(description="Run v4.1 numerical checks and write fresh JSON on success.")
    parser.add_argument("--output", type=Path, default=default,
                        help="write JSON atomically (default: data/verification_certificate_v41.json under the bundle root)")
    args = parser.parse_args(argv)
    out = args.output.expanduser().absolute()
    report = build_report()
    text = json.dumps(report, indent=2, allow_nan=False) + "\n"
    out.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp = tempfile.mkstemp(prefix=out.name + ".", suffix=".tmp", dir=out.parent)
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as f:
            f.write(text)
            f.flush()
            os.fsync(f.fileno())
        os.replace(tmp, out)
        dfd = os.open(out.parent, os.O_RDONLY)
        try:
            os.fsync(dfd)
        finally:
            os.close(dfd)
    except BaseException:
        try:
            os.unlink(tmp)
        except FileNotFoundError:
            pass
        raise
    print(text, end="")
    print(f"TIER III ENCODED NUMERICAL CHECKS: PASS; output={out}")


if __name__ == "__main__":
    main()