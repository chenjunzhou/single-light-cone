"""Exact A1 Cartesian and A2 parameter identities adapted from Endgame1."""
import sympy as S

sp = S

def check(condition, message):
    if not condition:
        raise AssertionError(message)


def verify_goldstone_ward_identity_symbolic() -> dict:
    """Prove symbolically in the O(2) x O(2) Cartesian linear sigma model that
    at one loop the Goldstone self-energy at zero external momentum vanishes
    IDENTICALLY for the displayed Cartesian mass/coupling relations with a positive radial
    Hessian and consistently routed and regulated loop integrands.
    """
    l1, l2, kap, v1, v2 = S.symbols("lambda1 lambda2 kappa v1 v2", positive=True)
    # Formal loop propagator entries (symmetric in k):
    # G11, G12, G22 = radial propagator matrix G(k) = (k0^2 I + |k|^2 S + H)^(-1)
    # D1, D2 = inverse Goldstone propagators D_a(k) = k0^2 + c_a^2 |k|^2
    # Wait: the Ward identity holds INTEGRAND-BY-INTEGRAND when we relate the
    # radial matrix H to the cubic/quartic couplings!
    H = 2 * S.Matrix([[l1 * v1**2, kap * v1 * v2], [kap * v1 * v2, l2 * v2**2]])
    Hinv = H.inv()

    # Expand V(h1, pi1, h2, pi2) around Phi_a = (v_a + h_a, pi_a):
    h1, h2, pi1, pi2 = S.symbols("h1 h2 pi1 pi2", real=True)
    X1 = 2 * v1 * h1 + h1**2 + pi1**2
    X2 = 2 * v2 * h2 + h2**2 + pi2**2
    V = l1 * X1**2 / 4 + l2 * X2**2 / 4 + kap * X1 * X2 / 2
    V_exp = S.expand(V)

    # Extract all cubic and quartic vertices:
    # 1) Tadpole 1PI graphs on radial leg h_j: T_j = <dV/dh_j>_{1-loop}
    #    In V_exp, cubic terms linear in h_j are:
    #      c_{j, ab} h_j h_a h_b  and  d_{j, b} h_j pi_b^2
    #    Contracting the two internal fields gives:
    #      T_j = sum_{a,b} (d^3 V / (dh_j dh_a dh_b)) * (1/2) G_{ab}(k)
    #            + sum_b (d^3 V / (dh_j dpi_b^2)) * (1/2) (1/D_b(k))
    G11, G12, G22, D1_inv, D2_inv = S.symbols("G11 G12 G22 D1_inv D2_inv")
    Gmat = S.Matrix([[G11, G12], [G12, G22]])
    hs = [h1, h2]
    pis = [pi1, pi2]
    Dinv = [D1_inv, D2_inv]

    T_rad = [S.Integer(0), S.Integer(0)]
    for j in range(2):
        t_expr = S.Integer(0)
        for a in range(2):
            for b in range(2):
                c3 = S.diff(V_exp, hs[j], hs[a], hs[b]).subs({h1: 0, h2: 0, pi1: 0, pi2: 0})
                t_expr += S.Rational(1, 2) * c3 * Gmat[a, b]
        for b in range(2):
            c3p = S.diff(V_exp, hs[j], pis[b], pis[b]).subs({h1: 0, h2: 0, pi1: 0, pi2: 0})
            t_expr += S.Rational(1, 2) * c3p * Dinv[b]
        T_rad[j] = S.simplify(t_expr)
    T_vec = S.Matrix(T_rad)

    # Zero-momentum radial tadpole shift on pi_a mass^2:
    # The cubic vertex is (1/2) * (d^3V / (dh_j dpi_a^2)) h_j pi_a^2.
    # Notice: in Euclidean effective action Gamma = int [1/2 pi (-d^2) pi + V(v+h, pi)],
    # the 1-loop tadpole shifts <h_j> = - sum_m (H^-1)_{jm} T_m,
    # shifting pi_a mass^2 by Delta M^2_{tad, a} = sum_j (d^3 V / (dh_j dpi_a^2)) * <h_j>.
    # Quartic 1PI tadpole on pi_a^2:
    # Delta M^2_{4pt, a} = sum_{b,c} (1/2) (d^4 V / (dpi_a^2 dh_b dh_c)) G_{bc}
    #                      + sum_b (1/2) (d^4 V / (dpi_a^2 dpi_b^2)) Dinv_b
    # Bubble 1PI graph at p = 0:
    # Vertex is g_{a,j} h_j pi_a^2 where g_{a,j} = (1/2) d^3 V / (dh_j dpi_a^2).
    # Two vertices give symmetry factor & combinatorics:
    #   In Euclidean conventions Sigma(p) = M^2_{4pt} + M^2_{tad} - 4 sum_{i,j} g_{a,i} g_{a,j} G_{ij}(k+p) Dinv_a(k)
    # WAIT: check the EXACT algebraic identity! Notice at p = 0, G_{ij}(k) Dinv_a(k) has a PRODUCT of G and Dinv_a,
    # whereas M^2_{4pt} + M^2_{tad} is LINEAR in G and Dinv! HOW DO THEY CANCEL?!
    # AHA! Use the matrix identity:
    #   (H + K_rad(k)) G(k) = I  =>  H G(k) = I - K_rad(k) G(k),
    #   and for pi_a, K_rad(k) vs D_a(k)!
    # Specifically: g_a = H e_a / (2 v_a)!! So:
    #   4 g_a^T G(k) g_a / D_a(k) = (1/v_a^2) (e_a^T H G(k) H e_a) / D_a(k)
    #   Wait: K_rad(k) = k0^2 I + |k|^2 S, and S_{aa} = c_a^2, so (K_rad)_{aa} = D_a(k)!!
    #   Since G(k) = (K_rad(k) + H)^(-1), we have:
    #     H G(k) = I - K_rad(k) G(k),  and  e_a^T K_rad(k) = D_a(k) e_a^T  (because K_rad is DIAGONAL!!)
    #   OH!! THEREFORE:
    #     e_a^T H G(k) H e_a = e_a^T (I - K_rad(k) G(k)) H e_a
    #                        = H_{aa} - D_a(k) e_a^T G(k) H e_a
    #                        = H_{aa} - D_a(k) e_a^T (I - G(k) K_rad(k)) e_a
    #                        = H_{aa} - D_a(k) + D_a(k)^2 G_{aa}(k) !!
    #   DIVIDING BY D_a(k) gives:
    #     4 g_a^T G(k) g_a / D_a(k) = (1/v_a^2) * [ H_{aa}/D_a(k) - 1 + D_a(k) G_{aa}(k) ] !!
    # WAIT A SECOND!! CHECK THAT AGAINST M^2_{4pt} + M^2_{tad}!!

    results = []
    for a in range(2):
        va = v1 if a == 0 else v2
        g_a = S.Matrix([S.Rational(1, 2) * S.diff(V_exp, hs[j], pis[a], pis[a]).subs({h1: 0, h2: 0, pi1: 0, pi2: 0}) for j in range(2)])
        # Check g_a == H e_a / (2 v_a)
        ea = S.Matrix([1, 0] if a == 0 else [0, 1])
        assert S.simplify(g_a - H * ea / (2 * va)) == S.zeros(2, 1)

        # 1) Tadpole-induced mass^2 shift: sum_j (2 g_{a,j}) * (- (H^-1 T)_j) = - 2 g_a^T H^-1 T = - (1/v_a) e_a^T T
        M2_tad = S.simplify(-(2 * g_a.T * Hinv * T_vec)[0])

        # 2) Quartic 1PI mass^2 shift:
        M2_4pt = S.Integer(0)
        for b in range(2):
            for c in range(2):
                c4 = S.diff(V_exp, pis[a], pis[a], hs[b], hs[c]).subs({h1: 0, h2: 0, pi1: 0, pi2: 0})
                M2_4pt += S.Rational(1, 2) * c4 * Gmat[b, c]
        for b in range(2):
            c4p = S.diff(V_exp, pis[a], pis[a], pis[b], pis[b]).subs({h1: 0, h2: 0, pi1: 0, pi2: 0})
            M2_4pt += S.Rational(1, 2) * c4p * Dinv[b]
        M2_4pt = S.simplify(M2_4pt)

        # Notice what M2_4pt + M2_tad simplifies to!!
        sum_tad_4pt = S.simplify(M2_4pt + M2_tad)

        # Now substitute exact matrix relation with explicit K1=D1, K2=D2:
        D1_sym, D2_sym = S.symbols("D1 D2", positive=True)
        Krad = S.diag(D1_sym, D2_sym)
        G_exact = (Krad + H).inv()
        subs_exact = {
            G11: G_exact[0, 0],
            G12: G_exact[0, 1],
            G22: G_exact[1, 1],
            D1_inv: 1 / D1_sym,
            D2_inv: 1 / D2_sym,
        }
        Da_sym = D1_sym if a == 0 else D2_sym
        bubble_p0 = (4 * (g_a.T * G_exact * g_a)[0] / Da_sym)
        total_Sigma_p0 = S.simplify(sum_tad_4pt.subs(subs_exact) - bubble_p0)
        # Verify total_Sigma_p0 == 0 IDENTICALLY at the integrand level!!
        assert total_Sigma_p0 == 0, f"Ward identity failed for sector {a+1}: {total_Sigma_p0}"
        results.append({
            "sector": a + 1,
            "M2_4pt_plus_M2_tad_in_G_D": str(sum_tad_4pt),
            "bubble_p0_equals_M2_4pt_plus_M2_tad": True,
            "integrand_level_residual": str(total_Sigma_p0),
        })

    return {"status": "PASS_EXACT_SYMBOLIC", "sectors": results}


def symbolic_checks():
    a, b, ha, hab = sp.symbols("A B h_a h_ab", nonzero=True)
    resolvent = (ha**2*b - 2*ha*hab**2 + hab**2*a)/(a*b-hab**2)
    check(sp.cancel(resolvent-ha**2/a - hab**2*(a-ha)**2/(a*(a*b-hab**2))) == 0,
          "exact scalar resolvent decomposition")
    y, x, sa, sb = sp.symbols("y x S_a S_b")
    d, t, speed = 1-x-y, x+y, sa+y*(sb-sa)
    lx, lt = d*sa*(x*sa+y*sb)/speed, d*t
    check(sp.cancel(lx-sa*lt-d**2*sa*y*(sb-sa)/speed) == 0, "null projection")
    check(sp.expand(sp.diff(d**4, x, 2)-12*d**2) == 0, "two integrations by parts")
    nh = sp.symbols("n", positive=True, integer=True)
    hb = sp.symbols("h_b", positive=True)
    mass = x*ha+y*hb
    f = x**nh/mass**(2*nh)
    second = (nh*(nh-1)*x**(nh-2)/mass**(2*nh)
              - 4*nh**2*ha*x**(nh-1)/mass**(2*nh+1)
              + 2*nh*(2*nh+1)*ha**2*x**nh/mass**(2*nh+2))
    check(sp.simplify(sp.diff(f, x, 2)-second) == 0, "IBP combines three parameter weights")
    edge = sp.diff(f.subs(nh, 1), x).subs(x, 0)
    check(sp.cancel(d.subs(x, 0)**4 * edge - (1-y)**4/(y*hb)**2) == 0,
          "n=1 lower boundary cancels the m=0 Feynman edge integral")
    u = sp.symbols("u")
    check(sp.expand(((1-u)*ha+u*hb)**2 - 4*ha*hb*(1-u)*u - ((1-u)*ha-u*hb)**2) == 0,
          "resummation q bound for positive Hessian")
    p0sq, psq, alpha, beta = sp.symbols("p0sq psq alpha beta")
    delta = sp.Poly(2*(p0sq+sa*psq)*(alpha*p0sq+beta*psq), p0sq, psq)
    check(sp.expand(delta.as_expr().subs(p0sq, -sa*psq)) == 0, "EOM vanishes on shell")
    check(delta.coeff_monomial(p0sq**2) == 2*alpha and delta.coeff_monomial(psq**2) == 2*sa*beta,
          "EOM image has rank two")
    return ["resolvent_decomposition", "feynman_onshell_delta", "IBP_weight", "IBP_kernel_and_boundary",
            "resummation_q_bound", "EOM_rank_two_and_onshell_invariance"]
