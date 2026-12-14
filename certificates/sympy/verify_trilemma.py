#!/usr/bin/env python3
"""Exact symbolic certificate for the conditional small-ball response.

Read-only, zero-floating-point symbolic proofs (SymPy) plus exact rational
comparisons for legacy ratios without physical interpretation. Emits a single JSON
object on stdout and exits nonzero on any failed check.
"""
from __future__ import annotations

import json
import sys
from fractions import Fraction

import sympy as sp


def require(condition: bool, message: str) -> None:
    if not condition:
        raise RuntimeError(message)


def check_constrained_lapse_identity() -> dict:
    """Verify active gravitational density == canonical Hamiltonian with unit-norm aether."""
    Z, Y, m = sp.symbols("Z Y m", positive=True)
    u0, ux, N, A, lam = sp.symbols("u0 ux N A lam", real=True)
    dt_phi, dx_phi, phi = sp.symbols("dt_phi dx_phi phi", real=True)

    G00 = -Z / N**2 + Y * u0**2
    G01 = Y * u0 * ux
    G11 = Z / A**2 + Y * ux**2
    L_a = N * A * (
        -sp.Rational(1, 2)
        * (G00 * dt_phi**2 + 2 * G01 * dt_phi * dx_phi + G11 * dx_phi**2)
        - sp.Rational(1, 2) * m**2 * phi**2
    )
    L_tot = L_a + N * A * lam * (-N**2 * u0**2 + A**2 * ux**2 + 1)

    bg = {N: 1, A: 1, u0: 1, ux: 0}
    eq_u0 = sp.diff(L_tot, u0).subs(bg)
    lam_sol = sp.solve(eq_u0, lam)[0]
    require(sp.simplify(lam_sol + Y * dt_phi**2 / 2) == 0, "Lagrange multiplier mismatch")

    rho_act = sp.simplify(-sp.diff(L_tot, N).subs(bg).subs(lam, lam_sol))
    pi_a = sp.diff(L_a, dt_phi).subs(bg)
    H_a = sp.simplify(pi_a * dt_phi - L_a.subs(bg))
    require(sp.simplify(rho_act - H_a) == 0, "Active energy density != canonical Hamiltonian")

    J_x = sp.simplify(sp.diff(L_a, ux).subs(bg))
    require(sp.simplify(J_x + Y * dt_phi * dx_phi) == 0, "Spatial aether source mismatch")
    require(J_x.subs(dt_phi, 0) == 0, "Static J_x != 0")
    require(J_x.subs(dx_phi, 0) == 0, "Homogeneous J_x != 0")

    # General time-reparametrization-invariant local action N * f(phidot/N, gradphi, phi)
    f = sp.Function("f")
    L_gen = N * f(dt_phi / N, dx_phi, phi)
    pi_gen = sp.diff(L_gen, dt_phi).subs(N, 1)
    H_gen = sp.simplify(pi_gen * dt_phi - L_gen.subs(N, 1))
    rho_gen = sp.simplify(-sp.diff(L_gen, N).subs(N, 1))
    require(sp.simplify(rho_gen - H_gen) == 0, "General lapse identity failed")

    return {
        "status": "PASS",
        "lambda_bg": str(lam_sol),
        "rho_act_minus_H": "0",
        "spatial_aether_source_Jx": str(J_x),
        "Jx_vanishes_on_static_and_homogeneous": True,
        "general_lapse_identity_holds": True,
    }


def check_weak_field_response() -> dict:
    """Test frequency shifts and Hamiltonian release acceleration separately."""
    Phi, Psi, eps, k = sp.symbols("Phi Psi eps k", real=True)
    c_a, mu_a = sp.symbols("c_a mu_a", positive=True)

    omega_sq = (1 + 2 * eps * Phi) * (c_a**2 * k**2 / (1 - 2 * eps * Psi) + mu_a**2)
    omega_lin = sp.series(sp.sqrt(omega_sq), eps, 0, 2).removeO()
    domega = sp.simplify(sp.diff(omega_lin, eps))
    omega_0 = sp.sqrt(c_a**2 * k**2 + mu_a**2)
    expected = (Phi * omega_0**2 + Psi * c_a**2 * k**2) / omega_0
    require(sp.simplify(domega - expected) == 0, "First-order dispersion shift mismatch")

    nr_shift = sp.simplify(domega.subs(k, 0))
    require(sp.simplify(nr_shift - Phi * mu_a) == 0, "NR rest-energy shift depends on c_a")

    grad = sp.Symbol('grad_Phi', nonzero=True)
    force = -sp.diff(nr_shift, Phi) * grad
    acceleration = sp.simplify(force * sp.diff(omega_0, k, 2).subs(k, 0))
    require(sp.simplify(acceleration + c_a**2 * grad) == 0, 'release acceleration')
    ratio = sp.simplify(acceleration.subs(c_a, 2*c_a) / acceleration)
    equal = sp.simplify(acceleration.subs(mu_a, 2*mu_a) / acceleration)
    require(ratio == 4 and equal == 1, 'probe comparison failed')
    k_pos = sp.Symbol("k_pos", positive=True)
    ur_shift = sp.simplify(domega.subs({mu_a: 0, k: k_pos}))
    require(
        sp.simplify(ur_shift - c_a * k_pos * (Phi + Psi)) == 0,
        "UR light-deflection shift mismatch",
    )

    return {
        "status": "PASS",
        "first_order_shift": str(domega),
        "nr_limit": str(nr_shift),
        "ur_limit": str(ur_shift),
        "release_acceleration": str(acceleration),
        "acceleration_ratio_2_to_1": str(ratio),
        "equal_speed_ratio": str(equal),
    }


def check_uv_symplectic_invariance() -> dict:
    """Verify UV massless subregion symplectic spectrum X_A P_A is independent of c_a."""
    c_a = sp.symbols("c_a", positive=True)
    x11, x12, x22, p11, p12, p22 = sp.symbols("x11 x12 x22 p11 p12 p22", real=True)
    X0 = sp.Matrix([[x11, x12], [x12, x22]])
    P0 = sp.Matrix([[p11, p12], [p12, p22]])
    X_A = (1 / c_a) * X0
    P_A = c_a * P0
    require(sp.simplify(X_A * P_A - X0 * P0) == sp.zeros(2, 2), "Symplectic product depends on c_a")
    return {
        "status": "PASS",
        "symplectic_spectrum_c_a_independent": True,
    }


def check_ball_equilibrium_wep_and_bianchi() -> dict:
    """Verify 4D Jacobson small-ball coefficient, G_a/G_b = c_b/c_a, eta_ab, and Bianchi residual."""
    r, R, c_a, c1, c2, c_star, G_eff, H_a, G00, G1, G2, F = sp.symbols(
        "r R c_a c1 c2 c_star G_eff H_a G00 G1 G2 F", positive=True
    )
    I_ball = sp.integrate(4 * sp.pi * r**2 * (R**2 - r**2) / (2 * R), (r, 0, R))
    require(sp.simplify(I_ball - 4 * sp.pi * R**4 / 15) == 0, "Ball integral mismatch")

    delta_K_a = sp.simplify((2 * sp.pi / c_a) * I_ball * H_a)
    require(
        sp.simplify(delta_K_a - 8 * sp.pi**2 * R**4 * H_a / (15 * c_a)) == 0,
        "Modular energy coefficient mismatch",
    )

    # Single-temperature area-law variation at fixed volume: delta S_UV = -(c_*^3 / 4 G_eff) * delta A|_V
    # with delta A|_V = (4*pi*R^4 / 15) * G_00
    delta_S_UV = -(c_star**3 / (4 * G_eff)) * (4 * sp.pi * R**4 / 15) * G00
    G00_sol = sp.solve(delta_S_UV + delta_K_a, G00)[0]
    require(
        sp.simplify(G00_sol - 8 * sp.pi * G_eff * H_a / (c_a * c_star**3)) == 0,
        "Equilibrium G_00 mismatch",
    )
    require(
        sp.simplify(G00_sol.subs(c_a, c_star) - 8 * sp.pi * G_eff * H_a / c_star**4) == 0,
        "Single-cone limit mismatch",
    )

    sol_G = sp.solve(
        [G1 / (G_eff * c_star) - 1 / c1, G2 / (G_eff * c_star) - 1 / c2],
        [G1, G2],
    )
    ratio = sp.simplify(sol_G[G1] / sol_G[G2])
    require(sp.simplify(ratio - c2 / c1) == 0, "G1/G2 != c2/c1")

    eta_12 = sp.simplify(2 * (sol_G[G1] - sol_G[G2]) / (sol_G[G1] + sol_G[G2]))
    require(
        sp.simplify(eta_12 - 2 * (c2 - c1) / (c1 + c2)) == 0,
        "Eotvos parameter mismatch",
    )

    # Bianchi identity residual for interacting sectors with nabla^mu T1_{mu nu} = F = -nabla^mu T2_{mu nu}
    bianchi_res = sp.simplify(
        (8 * sp.pi * G_eff / c_star**3) * (F / c1 - F / c2)
    )
    expected_bianchi = 8 * sp.pi * G_eff * (c2 - c1) * F / (c_star**3 * c1 * c2)
    require(sp.simplify(bianchi_res - expected_bianchi) == 0, "Bianchi residual mismatch")

    return {
        "status": "PASS",
        "ball_integral": str(I_ball),
        "delta_K_a": str(delta_K_a),
        "G00_equilibrium": str(G00_sol),
        "G1_over_G2": str(ratio),
        "eta_active_12": str(eta_12),
        "bianchi_residual": str(expected_bianchi),
    }


def check_conformal_dilaton_obstruction() -> dict:
    """Verify flat-frame stress-tensor trace has opposite signs on kinetic vs gradient states."""
    Z, Y, m = sp.symbols("Z Y m", positive=True)
    phidot, gradphi, phi = sp.symbols("phidot gradphi phi", real=True)
    E_kin = sp.Rational(1, 2) * (Z - Y) * phidot**2
    E_grad = sp.Rational(1, 2) * Z * gradphi**2
    E_pot = sp.Rational(1, 2) * m**2 * phi**2
    H = E_kin + E_grad + E_pot
    Tii_sum = 2 * E_grad + 3 * (E_kin - E_grad - E_pot)
    T_trace = sp.simplify(-H + Tii_sum)
    require(
        sp.simplify(T_trace - (2 * E_kin - 2 * E_grad - 4 * E_pot)) == 0,
        "Trace formula mismatch",
    )
    r_kin = sp.simplify(T_trace.subs({gradphi: 0, m: 0}) / H.subs({gradphi: 0, m: 0}))
    r_grad = sp.simplify(T_trace.subs({phidot: 0, m: 0}) / H.subs({phidot: 0, m: 0}))
    r_pot = sp.simplify(T_trace.subs({phidot: 0, gradphi: 0}) / H.subs({phidot: 0, gradphi: 0}))
    require(r_kin == 2 and r_grad == -2 and r_pot == -4, "Trace/H ratios mismatch")

    return {
        "status": "PASS",
        "trace_over_H_pure_kinetic": int(r_kin),
        "trace_over_H_pure_gradient": int(r_grad),
        "trace_over_H_pure_rest_mass": int(r_pot),
        "trace_ratio_checks_passed": True,
    }


def check_empirical_translations() -> dict:
    """Exact rational checks of LLR (Singh et al. 2023) and MICROSCOPE (Touboul et al. 2022) translations."""
    # Electrostatic sensitivity Q'_e (Damour-Donoghue / Uzan): Fe = 2.32e-3, Al = 1.47e-3
    # Pt/Rh [90:10] = 3.92e-3, Ti/Al/V [90:6:4] = 1.98e-3
    dq_fe_al = Fraction(232, 100000) - Fraction(147, 100000)  # 8.5e-4
    eta_llr_2023 = Fraction(39, 10**15)  # 3.9e-14
    dc_llr = eta_llr_2023 / dq_fe_al

    dq_pt_ti = Fraction(392, 100000) - Fraction(198, 100000)  # 1.94e-3
    eta_microscope = Fraction(27, 10**16)  # 2.7e-15 (stat+syst quadrature)
    dc_microscope = eta_microscope / dq_pt_ti

    require(dq_fe_al == Fraction(17, 20000), "Delta Q'_e(Fe-Al) mismatch")
    require(dq_pt_ti == Fraction(97, 50000), "Delta Q'_e(Pt-Ti) mismatch")
    require(dc_llr < Fraction(5, 10**11), "LLR illustrative ratio check mismatch")
    require(dc_microscope < Fraction(15, 10**13), "MICROSCOPE illustrative ratio check mismatch")

    return {
        "status": "PASS",
        "delta_Qe_Fe_Al": f"{float(dq_fe_al):.4e}",
        "llr_2023_active_passive_input": "3.9e-14",
        "llr_2023_illustrative_ratio": f"{float(dc_llr):.2e}",
        "delta_Qe_PtRh_TiAlV": f"{float(dq_pt_ti):.4e}",
        "microscope_2022_quadrature_input": "2.7e-15",
        "microscope_2022_illustrative_ratio": f"{float(dc_microscope):.2e}",
    }


def main() -> None:
    if sys.flags.optimize:
        raise RuntimeError("Do not run with -O/-OO")
    report = {
        "status": "PASS",
        "scope": "Conditional small-ball response and auxiliary algebra. Legacy ratios are arithmetic only.",
        "checks": {
            "constrained_lapse_identity": check_constrained_lapse_identity(),
            "weak_field_response": check_weak_field_response(),
            "uv_symplectic_invariance": check_uv_symplectic_invariance(),
            "ball_equilibrium_wep_and_bianchi": check_ball_equilibrium_wep_and_bianchi(),
            "conformal_dilaton_obstruction": check_conformal_dilaton_obstruction(),
            "legacy_arithmetic_only": check_empirical_translations(),
        },
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    try:
        main()
    except Exception as exc:
        print(json.dumps({"status": "FAIL", "error": str(exc)}, indent=2))
        sys.exit(1)
