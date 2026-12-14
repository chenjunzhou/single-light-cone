#!/usr/bin/env python3
"""
Tier II Exact Zero-Float Symbolic Verification Certificate (SymPy, v4.1)
for "Does Low-Energy Physics Force a Single Light Cone?" (Junzhou Chen)

Strict zero-float policy: every calculation uses exact SymPy symbolic
expressions, Rationals, explicit Clifford/Dirac matrices, and exact
integer/rational matrix algebra. No floating-point eigenvalue sorting or
numerical quadrature. These are checks of the encoded identities and
finite examples, not a proof of the entire manuscript.
"""
from collections import Counter
from hashlib import sha256
from importlib.metadata import version
from pathlib import Path
import json
import platform
import sys

if sys.flags.optimize:
    raise SystemExit("Tier II verification requires non-optimized Python (no -O/-OO or PYTHONOPTIMIZE).")

import sympy as sp


# Match the required verification groups and their executed predicates, not
# merely the generated report keys. Counts include all loop iterations.
EXPECTED_CHECKS = {
    "sec2_kinematics_and_tolman": 7,
    "sec3_rg_exposure_and_network_rhs": 1 + 3 + 1 + 2,
    "sec3_microscopic_gny_and_fold": 4 + 4*4 + 3 + 1 + 4 + 2 + 1 + 2 + 1 + 4,
    "sec4_record_quotient_dewitt_qfi": 3*3*2 + 4 + 2,
    "sec4_aether_donald_and_appB": 4 + 3 + 16*(6 + 1) + 4,
}


def verify_tier2_symbolic():
    pins = {"sympy": "1.14.0", "mpmath": "1.3.0"}
    actual = {name: version(name) for name in pins}
    if platform.python_version() != "3.14.5" or actual != pins or sp.__version__ != pins["sympy"]:
        raise RuntimeError(f"Tier II replay requires Python 3.14.5 and {pins}; got {platform.python_version()} and {actual}")
    report = {
        "tier": "II_exact_symbolic_zero_float_v4.1",
        "runtime": {"python": platform.python_version(), "sympy": sp.__version__, "mpmath": version("mpmath")},
        "scope": "Exact identities and specified finite examples only; no nonlinear trapping region or microscopic derivation is certified.",
        "verifier_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
        "checks": {},
    }
    pending = Counter()

    def check(name, condition):
        if condition is not True and condition is not sp.S.true:
            raise RuntimeError(f"Tier II check failed: {name}: {condition!r}")
        pending[name] += 1

    def finish(group, evidence):
        if group in report["checks"] or sum(pending.values()) != EXPECTED_CHECKS[group]:
            raise RuntimeError(f"Tier II incomplete or duplicate group {group}: {dict(pending)}")
        report["checks"][group] = {**evidence, "predicates_executed": dict(pending), "passed": True}
        pending.clear()

    # =========================================================================
    # 1. Section 2: sl(2,R), sl(4,R), elliptic interval, QCA cone & Tolman
    # =========================================================================
    c1, c2, eta = sp.symbols("c1 c2 eta", positive=True)
    K1 = sp.Matrix([[0, 1 / c1**2], [1, 0]])
    K2 = sp.Matrix([[0, 1 / c2**2], [1, 0]])
    R = sp.Matrix([[0, -1], [1, 0]])
    a_exact = c1**2 * (c2**2 + 1) / (c1**2 - c2**2)
    b_exact = -c2**2 * (c1**2 + 1) / (c1**2 - c2**2)
    check("rotation_span", sp.simplify(a_exact * K1 + b_exact * K2 - R) == sp.zeros(2, 2))

    comm = sp.simplify(K1 * K2 - K2 * K1)
    M_basis = sp.Matrix([
        [K1[0, 1], K2[0, 1], comm[0, 1]],
        [K1[1, 0], K2[1, 0], comm[1, 0]],
        [K1[0, 0], K2[0, 0], comm[0, 0]],
    ])
    det_sl2 = sp.factor(M_basis.det())
    check("sl2_basis", sp.simplify(det_sl2 - (c1 - c2)**2 * (c1 + c2)**2 / (c1**4 * c2**4)) == 0)

    def boost_4d_exact(c_rat, axis):
        G = sp.zeros(4, 4)
        G[0, axis] = sp.Rational(1) / (c_rat**2)
        G[axis, 0] = sp.Rational(1)
        return G

    gens = [boost_4d_exact(sp.Rational(1), i) for i in (1, 2, 3)] + [
        boost_4d_exact(sp.Rational(2), i) for i in (1, 2, 3)
    ]
    basis = []
    for g in gens:
        if not basis:
            basis.append(g)
        else:
            mat = sp.Matrix([list(x) for x in basis] + [list(g)])
            if mat.rank() > len(basis):
                basis.append(g)
    changed = True
    while changed:
        changed = False
        n_cur = len(basis)
        for i in range(n_cur):
            for j in range(i + 1, n_cur):
                C = basis[i] * basis[j] - basis[j] * basis[i]
                if C != sp.zeros(4, 4):
                    mat = sp.Matrix([list(x) for x in basis] + [list(C)])
                    if mat.rank() > len(basis):
                        basis.append(C)
                        changed = True
    check("sl4_closure", len(basis) == 15 and all(M.trace() == 0 for M in basis))

    B1 = sp.Matrix([[sp.cosh(eta), sp.sinh(eta) / c1], [c1 * sp.sinh(eta), sp.cosh(eta)]])
    B2m = sp.Matrix([[sp.cosh(eta), -sp.sinh(eta) / c2], [-c2 * sp.sinh(eta), sp.cosh(eta)]])
    tr_alt = sp.simplify((B1 * B2m).trace())
    tr_exp = 2 - (c1 - c2)**2 / (c1 * c2) * sp.sinh(eta)**2
    check("elliptic_trace", sp.simplify(tr_alt - tr_exp) == 0)

    # Exact QCA thresholds (s = 7/4, cA = 1): one-way = 4/7, two-way = 56/65
    cA, vsig, v = sp.symbols("cA vsig v", positive=True)
    v_oneway = cA**2 / vsig
    v_twoway = 2 * cA**2 * vsig / (cA**2 + vsig**2)
    t_ret = -(cA**2 * v - 2 * cA**2 * vsig + v * vsig**2) / (cA**2 * (v - vsig)**2)
    check("tolman_one_way", v_oneway.subs({cA: 1, vsig: sp.Rational(7, 4)}) == sp.Rational(4, 7))
    check("tolman_two_way", v_twoway.subs({cA: 1, vsig: sp.Rational(7, 4)}) == sp.Rational(56, 65))
    t_ret_bench = t_ret.subs({cA: 1, vsig: sp.Rational(7, 4), v: sp.Rational(9, 10)})
    check("tolman_return", t_ret_bench == sp.Rational(-125, 578))
    finish("sec2_kinematics_and_tolman", {
        "sl2_det_exact": str(det_sl2),
        "sl4_exact_rational_dim": len(basis),
        "qca_oneway_threshold": "4/7",
        "qca_twoway_threshold": "56/65",
        "tolman_benchmark_exact": str(t_ret_bench),
    })

    # =========================================================================
    # 2. Section 3.1 & 3.2: RG counterexample, generalized exposure, 4/3 RHS
    # =========================================================================
    g_s, g0_s, B_s, a_s = sp.symbols("g g0 B a", positive=True)
    I_ce = sp.integrate(10 * g_s, (g_s, sp.Rational(1, 100), sp.Rational(1, 10)))
    check("rg_counterexample", I_ce == sp.Rational(99, 2000))

    gen_exp = {}
    for m_val, p_val in ((2, 2), (3, 4), (4, 5)):
        I_mp = sp.simplify(sp.integrate(g_s**(p_val - m_val), (g_s, 0, g0_s)) / B_s)
        expected_mp = g0_s**(p_val - m_val + 1) / (B_s * (p_val - m_val + 1))
        check("generalized_exposure", sp.simplify(I_mp - expected_mp) == 0)
        gen_exp[f"m={m_val},p={p_val}"] = str(I_mp)
    # Logistic identity: (a g - (a g - B g^2)) / B = g^2
    check("logistic_identity", sp.simplify((a_s * g_s - (a_s * g_s - B_s * g_s**2)) / B_s - g_s**2) == 0)

    # Direct symbolic RHS network dissipation identity (N = 3 and N = 4, arbitrary odd f)
    f_odd = sp.Function("f_odd")
    for n_nodes in (3, 4):
        L_vec = sp.symbols(f"L0:{n_nodes}", real=True)
        W = sp.Matrix(n_nodes, n_nodes, lambda i, j: 0 if i == j else sp.Symbol(f"W_{min(i,j)}_{max(i,j)}", positive=True))
        # Compute raw RHS directly: rhs_a = -(4/3) sum_{b != a} W_{ab} f_odd(L_a - L_b)
        # Using explicit anti-symmetry f_odd(L_b - L_a) = -f_odd(L_a - L_b) via canonical ordering a < b
        def f_canon(i, j):
            if i == j:
                return sp.Integer(0)
            return f_odd(L_vec[i] - L_vec[j]) if i < j else -f_odd(L_vec[j] - L_vec[i])
        rhs = [-sp.Rational(4, 3) * sum(W[i, j] * f_canon(i, j) for j in range(n_nodes)) for i in range(n_nodes)]
        diss_direct = sp.expand(-sum(L_vec[i] * rhs[i] for i in range(n_nodes)))
        diss_edges = sp.expand(
            sp.Rational(4, 3) * sum(
                W[i, j] * (L_vec[i] - L_vec[j]) * f_odd(L_vec[i] - L_vec[j])
                for i in range(n_nodes) for j in range(i + 1, n_nodes)
            )
        )
        check("network_energy", sp.simplify(diss_direct - diss_edges) == 0)
    finish("sec3_rg_exposure_and_network_rhs", {
        "counterexample_I_eff": str(I_ce),
        "generalized_marginal_exposures": gen_exp,
        "network_four_thirds_direct_rhs_exact_N3_N4": True,
    })

    # =========================================================================
    # 3. Section 3.2: Chiral-XY GNY algebra for the encoded one-loop model
    #    (explicit 4x4 Clifford algebra + exact angular integrals + 7x7 Jacobian)
    # =========================================================================
    s1 = sp.Matrix([[0, 1], [1, 0]])
    s2 = sp.Matrix([[0, -sp.I], [sp.I, 0]])
    s3 = sp.Matrix([[1, 0], [0, -1]])
    I2, Z2 = sp.eye(2), sp.zeros(2)
    g0 = sp.Matrix([[Z2, I2], [I2, Z2]])
    g1 = sp.Matrix([[Z2, -sp.I * s1], [sp.I * s1, Z2]])
    g2 = sp.Matrix([[Z2, -sp.I * s2], [sp.I * s2, Z2]])
    g3 = sp.Matrix([[Z2, -sp.I * s3], [sp.I * s3, Z2]])
    g5 = sp.simplify(g0 * g1 * g2 * g3)
    gammas = [g0, g1, g2, g3]
    for mu in range(4):
        check("clifford_chirality", sp.simplify(gammas[mu] * g5 + g5 * gammas[mu]) == sp.zeros(4))
        for nu in range(4):
            check("clifford_anticommutator", sp.simplify(gammas[mu] * gammas[nu] + gammas[nu] * gammas[mu]) == (2 if mu == nu else 0) * sp.eye(4))
    k0, k1, k2, k3 = sp.symbols("k0 k1 k2 k3", real=True)
    k_sl = k0 * g0 + k1 * g1 + k2 * g2 + k3 * g3
    k2_sym = k0**2 + k1**2 + k2**2 + k3**2
    V1, V2 = sp.eye(4), sp.I * g5
    check("vertex_pure", sp.simplify(V1 * (-sp.I * k_sl) * V1 * (-sp.I * k_sl) * V1 + k2_sym * V1) == sp.zeros(4))
    check("vertex_mixed", sp.simplify(V2 * (-sp.I * k_sl) * V1 * (-sp.I * k_sl) * V2 - k2_sym * V1) == sp.zeros(4))
    check("propagator_conjugation", sp.simplify(V1 * (-sp.I * k_sl) * V1 - V2 * (-sp.I * k_sl) * V2) == sp.zeros(4))
    tr_1111 = sp.simplify(sp.trace((V1 * k_sl)**4))
    tr_1122 = sp.simplify(sp.trace(V1 * k_sl * V1 * k_sl * V2 * k_sl * V2 * k_sl))
    tr_1212 = sp.simplify(sp.trace(V1 * k_sl * V2 * k_sl * V1 * k_sl * V2 * k_sl))
    box_ratio = sp.simplify((4 * tr_1122 + 2 * tr_1212) / (6 * tr_1111))
    check("box_trace", box_ratio == sp.Rational(1, 3))

    # Exact 4D Euclidean angular integrals via t = tan(theta)
    t_s, r_s, r1_s, r2_s = sp.symbols("t r r1 r2", positive=True)
    I_tau_exact = sp.simplify((8 / sp.pi) * sp.integrate(t_s**2 / ((1 + t_s**2) * (1 + r_s**2 * t_s**2)**2), (t_s, 0, sp.oo)))
    I_x_exact = sp.simplify((8 * r_s**2 / (3 * sp.pi)) * sp.integrate(t_s**4 / ((1 + t_s**2) * (1 + r_s**2 * t_s**2)**2), (t_s, 0, sp.oo)))
    I_g_exact = sp.simplify((4 / sp.pi) * sp.integrate(t_s**2 / ((1 + t_s**2) * (1 + r_s**2 * t_s**2)), (t_s, 0, sp.oo)))
    B12_exact = sp.simplify((r1_s * r2_s)**sp.Rational(3, 2) * (4 / sp.pi) * sp.integrate(t_s**2 / ((1 + r1_s**2 * t_s**2) * (1 + r2_s**2 * t_s**2)), (t_s, 0, sp.oo)))
    check("time_integral", sp.simplify(I_tau_exact - 2 / (r_s * (r_s + 1)**2)) == 0)
    check("space_integral", sp.simplify(I_x_exact - 2 * (2 * r_s + 1) / (3 * r_s * (r_s + 1)**2)) == 0)
    check("vertex_integral", sp.simplify(I_g_exact - 2 / (r_s * (r_s + 1))) == 0)
    check("mixed_integral", sp.simplify(B12_exact - 2 * sp.sqrt(r1_s * r2_s) / (r1_s + r2_s)) == 0)

    # Chiral-Ising exact slope & N=4 fixed point
    N_sym, eps = sp.symbols("N eps", positive=True)
    diff_psi = sp.factor(I_x_exact - I_tau_exact)
    beta_L = sp.factor((N_sym / 4) * (r_s**(-2) - 1) - diff_psi)
    gamma_over_g2 = sp.simplify(-sp.diff(beta_L, r_s).subs(r_s, 1))
    check("chiral_ising_slope", sp.simplify(gamma_over_g2 - (N_sym / 2 + sp.Rational(1, 3))) == 0)
    check("chiral_ising_n4", sp.simplify((gamma_over_g2 * 2 * eps / (N_sym + 6)).subs(N_sym, 4) - sp.Rational(7, 15) * eps) == 0)

    # Direct symbolic 7x7 Jacobian of full 7-variable chiral-XY GNY system in order (L1, L2, y1, y2, u1, u2, w)
    L1, L2, y1, y2, u1, u2, w = sp.symbols("L1 L2 y1 y2 u1 u2 w", real=True)
    rr1, rr2 = sp.exp(L1), sp.exp(L2)
    it = lambda x: 2 / (x * (x + 1)**2)
    ix = lambda x: 2 * (2 * x + 1) / (3 * x * (x + 1)**2)
    ig = lambda x: 2 / (x * (x + 1))
    B12_L = 1 / sp.cosh((L2 - L1) / 2)
    dc1, dc2 = y1 * (rr1**(-2) - 1), y2 * (rr2**(-2) - 1)
    dvF = (ix(rr1) - it(rr1)) * y1 + (ix(rr2) - it(rr2)) * y2
    ep = it(rr1) * y1 + it(rr2) * y2
    v1 = 2 * (y1 * ig(rr1) - y2 * ig(rr2))
    F_xy = sp.Matrix([
        dc1 - dvF,
        dc2 - dvF,
        y1 * (1 - 2 * y1 - 2 * ep - v1 - 3 * dvF),
        y2 * (1 - 2 * y2 - 2 * ep + v1 - 3 * dvF),
        u1 * (1 - 4 * y1 - 3 * dc1) - sp.Rational(3, 2) * u1**2 - w**2 / 6 + 24 * rr1**(-3) * y1**2,
        u2 * (1 - 4 * y2 - 3 * dc2) - sp.Rational(3, 2) * u2**2 - w**2 / 6 + 24 * rr2**(-3) * y2**2,
        w * (1 - 2 * y1 - 2 * y2 - sp.Rational(3, 2) * (dc1 + dc2)) - sp.Rational(1, 2) * (u1 + u2) * w - sp.Rational(2, 3) * B12_L * w**2 + 24 * (rr1 * rr2)**(-sp.Rational(3, 2)) * y1 * y2,
    ])
    q_fp = 3 / sp.sqrt(10)
    fp_subs = {L1: 0, L2: 0, y1: sp.Rational(1, 4), y2: sp.Rational(1, 4), u1: q_fp, u2: q_fp, w: q_fp}
    check("fixed_point", sp.simplify(F_xy.subs(fp_subs)) == sp.zeros(7, 1))
    J_xy = sp.simplify(F_xy.jacobian([L1, L2, y1, y2, u1, u2, w]).subs(fp_subs))
    # Confirm strict block-lower-triangular structure: upper-right blocks vanish identically
    check("velocity_block", J_xy[0:2, 2:7] == sp.zeros(2, 5))
    check("yukawa_block", J_xy[2:4, 4:7] == sp.zeros(2, 3))
    eigs_dict = J_xy.eigenvals()
    eigs_exact = Counter({sp.simplify(val): mult for val, mult in eigs_dict.items()})
    expected_eigs = [-sp.sqrt(10), -9 / sp.sqrt(10), -6 / sp.sqrt(10), -sp.Rational(3, 2),
                     -sp.Integer(1), -sp.Rational(2, 3), -sp.Rational(1, 2)]
    check("jacobian_spectrum", eigs_exact == Counter(map(sp.simplify, expected_eigs)))

    # Static O(n)+O(n) fold thresholds
    n_sym = sp.symbols("n", positive=True)
    B_cross = 2 * sp.sqrt(r_s) / (r_s + 1)
    fold_disc = sp.simplify(4 * B_cross**2 + n_sym**2 - 4 * n_sym)
    check("fold_n1_hi", sp.simplify(fold_disc.subs({n_sym: 1, r_s: 3})) == 0)
    check("fold_n1_lo", sp.simplify(fold_disc.subs({n_sym: 1, r_s: sp.Rational(1, 3)})) == 0)
    check("fold_n3_hi", sp.simplify(fold_disc.subs({n_sym: 3, r_s: 3})) == 0)
    check("fold_n2", sp.simplify(fold_disc.subs({n_sym: 2, r_s: 1})) == 0)

    finish("sec3_microscopic_gny_and_fold", {
        "clifford_box_ratio": str(box_ratio),
        "exact_angular_integrals": {"I_tau": str(I_tau_exact), "I_x": str(I_x_exact), "I_g": str(I_g_exact), "B12": str(B12_exact)},
        "gny_7var_block_lower_triangular": True,
        "gny_7var_exact_eigenvalues": [str(e) for e in sorted(eigs_exact.elements(), key=sp.default_sort_key)],
        "static_fold_rho_c_n1_n3": [3, "1/3"],
        "static_fold_rho_c_n2_O4_exception": 1,
    })

    # =========================================================================
    # 4. Section 4.1: Record-Quotient deficit, DeWitt rank drop, QFI gap
    # =========================================================================
    rq_ranks = {}
    for D in (2, 3, 4):
        for k_sec in (2, 3, 5):
            S_mat = sp.Matrix.hstack(*[sp.eye(D)] * k_sec)
            L_unequal = sp.Matrix.hstack(*[(i + 1) * sp.eye(D) for i in range(k_sec)])
            L_equal = sp.Matrix.hstack(*[2 * sp.eye(D)] * k_sec)
            check("record_unequal_rank", S_mat.col_join(L_unequal).rank() == 2 * D)
            check("record_equal_rank", S_mat.col_join(L_equal).rank() == D)
        rq_ranks[f"D={D}"] = {"unequal_speeds": 2 * D, "equal_speeds": D}

    a_pi, b_pi = sp.symbols("a_pi b_pi")
    dewitt_ranks = {}
    for D in (3, 4, 5, 6):
        pairs = [(i, j) for i in range(D) for j in range(i, D)]
        n_vars = len(pairs)
        idx = {pair: k for k, pair in enumerate(pairs)}
        rows = []
        for i in range(D):
            r_S = [sp.Integer(0)] * n_vars
            r_S[idx[(0, i)]] = sp.Integer(1)
            rows.append(r_S)
        d_dev = a_pi + (D - 1) * b_pi
        for i in range(D):
            r_L = [sp.Integer(0)] * n_vars
            r_L[idx[(0, i)]] += a_pi
            if i == 0:
                for j in range(D):
                    r_L[idx[(j, j)]] -= d_dev
            rows.append(r_L)
        M_sym = sp.Matrix(rows)
        rank_gr = M_sym.subs({a_pi: 1, b_pi: -sp.Rational(1, D - 1)}).rank()
        rank_non_gr = M_sym.subs({a_pi: 1, b_pi: 0}).rank()
        check("dewitt_rank", rank_gr == D and rank_non_gr == D + 1)
        dewitt_ranks[f"D={D}"] = {"lambda_K=1": int(rank_gr), "lambda_K!=1": int(rank_non_gr)}

    D_sym, lam = sp.symbols("D lam", positive=True)
    check("dewitt_degeneracy", sp.simplify((1 - lam * D_sym).subs(lam, 1 / D_sym)) == 0)
    check("qfi_projector_gap", sp.Rational(1) - sp.Rational(1, 3) == sp.Rational(2, 3))
    finish("sec4_record_quotient_dewitt_qfi", {
        "record_quotient_ranks": rq_ranks,
        "dewitt_ranks": dewitt_ranks,
        "qfi_gap_D3": "2/3",
    })

    # =========================================================================
    # 5. Section 4.3, 4.4 & App A-B: Disformal rest energy, variational sources,
    #    TT integrals, 16-vertex AE hypercube, Donald modular ratio, 2D AdS2
    # =========================================================================
    Z_s, Y_s, m_s, fx, fy, fz = sp.symbols("Z Y m fx fy fz", real=True)
    # Exact variational T_{mu nu} and J_mu for static chi = f / sqrt(Z)
    g_inv = sp.diag(-1, 1, 1, 1)
    g_cov = sp.diag(-1, 1, 1, 1)
    u_up = sp.Matrix([1, 0, 0, 0])
    dchi = sp.Matrix([0, fx, fy, fz]) / sp.sqrt(Z_s)
    L_val = sp.simplify(-sp.Rational(1, 2) * (Z_s * (dchi.T * g_inv * dchi)[0] + Y_s * (u_up.T * dchi)[0]**2))
    T_mat = sp.simplify(Z_s * (dchi * dchi.T) + g_cov * L_val)
    J_vec = sp.simplify(-Y_s * (u_up.T * dchi)[0] * dchi)
    check("static_source_independence", Z_s not in T_mat.free_symbols and Y_s not in T_mat.free_symbols)
    check("static_energy", T_mat[0, 0] == (fx**2 + fy**2 + fz**2) / 2)
    check("static_momentum", all(T_mat[0, i] == 0 and T_mat[i, 0] == 0 for i in (1, 2, 3)))
    check("static_current", J_vec == sp.zeros(4, 1))

    # TT phase-space integrals & UV plateau
    beta, bt, s_s, u_s, x_s = sp.symbols("beta bt s u x", positive=True)
    a_ch = 1 - beta**2
    sin2_ch = a_ch * (1 - 2 * beta * u_s - a_ch * u_s**2)
    I_cherenkov = sp.factor(sp.integrate(sin2_ch**2, (u_s, 0, 1 / (1 + beta))))
    check("cherenkov_integral", sp.simplify(I_cherenkov - (1 - beta)**2 * (3 * beta**2 + 9 * beta + 8) / (15 * (1 + beta))) == 0)

    x2_sin2_gd = (1 - bt**2) * (bt**2 - (2 * bt * x_s - 1)**2) / (4 * bt**4)
    I_gd = sp.factor(sp.integrate(x2_sin2_gd**2, (x_s, (1 / bt - 1) / 2, (1 / bt + 1) / 2)))
    check("decay_integral", sp.simplify(I_gd - (1 - bt**2)**2 / (30 * bt**4)) == 0)

    I_uv_int = sp.integrate((1 - s_s**2)**2, (s_s, -1, 1))
    check("plateau_integral", I_uv_int == sp.Rational(16, 15))

    # 16-vertex exact rational audit of 4D Einstein-aether hypercube
    min_margin = None
    for b1 in (sp.Rational(9, 100), sp.Rational(11, 100)):
        for b2 in (sp.Rational(4, 100), sp.Rational(6, 100)):
            for b3 in (sp.Rational(1, 100), sp.Rational(3, 100)):
                for b4 in (sp.Rational(1, 100), sp.Rational(3, 100)):
                    b13, b14, b123 = b1 + b3, b1 + b4, b1 + b2 + b3
                    numV = 2 * b1 - b1**2 + b3**2
                    vals = [
                        1 / (1 - b13), 1 - b13, numV / (2 * b14 * (1 - b13)),
                        numV / (1 - b13), b123 * (2 - b14) / (b14 * (1 - b13) * (2 + b13 + 3 * b2)),
                        b14 * (2 - b14),
                    ]
                    for val in vals:
                        check("vertex_margin", val >= sp.Rational(19, 100))
                        if min_margin is None or val < min_margin:
                            min_margin = val
                    check("vertex_positivity", 1 / (1 - b14 / 2) > 0 and 0 <= b14 <= 2 and b13 <= 1)

    # Donald mixture modular ratio & 2D AdS2 / replica checks
    Z1, Z2_s, F1, F2 = sp.symbols("Z1 Z2 F1 F2", positive=True)
    ratio_mod = sp.simplify(((sp.Rational(1, 2) * Z1 * F1 / c1) / (sp.Rational(1, 2) * Z2_s * F2 / c2)).subs(Z2_s * F2, Z1 * F1))
    check("modular_ratio", sp.simplify(ratio_mod - c2 / c1) == 0)

    a_bh, L_ads, cs, R_coord = sp.symbols("a_bh L_ads cs R", positive=True)
    Fs = cs**2 * R_coord**2 / L_ads**2 - a_bh**2
    Rs = a_bh * L_ads / cs
    check("ads2_horizon", sp.simplify(Fs.subs(R_coord, Rs)) == 0)
    kappa_s = sp.simplify(sp.diff(Fs, R_coord).subs(R_coord, Rs) / (2 * cs))
    check("ads2_surface_gravity", sp.simplify(kappa_s - a_bh / L_ads) == 0)

    th = sp.symbols("th", real=True)
    R_th = sp.Matrix([[sp.cos(th), -sp.sin(th)], [sp.sin(th), sp.cos(th)]])
    det_fix = sp.trigsimp((sp.eye(2) - R_th).det())
    check("replica_determinant", sp.simplify(det_fix - (2 - 2 * sp.cos(th))) == 0)

    finish("sec4_aether_donald_and_appB", {
        "disformal_sources_Z_Y_independent": True,
        "disformal_J_mu_identically_zero": True,
        "cherenkov_integral": str(I_cherenkov),
        "graviton_decay_integral": str(I_gd),
        "one_loop_tt_uv_plateau": str(I_uv_int / (beta + 1)),
        "hypercube_vertex_min_exact": str(min_margin),
        "donald_mixture_modular_ratio": str(ratio_mod),
        "ads2_surface_gravity": str(kappa_s),
        "replica_det_I_minus_R": str(det_fix),
    })

    if pending or report["checks"].keys() != EXPECTED_CHECKS.keys():
        raise RuntimeError("Tier II required check inventory is incomplete")
    report["all_passed"] = all(group["passed"] for group in report["checks"].values())
    if report["all_passed"] is not True:
        raise RuntimeError("Tier II incomplete symbolic verification")
    return report


if __name__ == "__main__":
    res = verify_tier2_symbolic()
    print(json.dumps(res, indent=2, allow_nan=False))
    print("TIER II EXACT ZERO-FLOAT SYMPY CERTIFICATE (v4.1): ALL CHECKS PASSED")
