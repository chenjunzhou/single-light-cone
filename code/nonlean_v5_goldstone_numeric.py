"""A1 direct 3-body MC and bubble; A2 independent Feynman parameter bubble.
Adapted numerical kernels from Endgame1; see CERTIFICATES-nonlean.md.
"""
import math
import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.special import roots_legendre

def direct_3body_gamma_over_C2_p9(r: float, n_mc: int = 400_000, seed: int = 20261209) -> dict:
    """Compute Gamma / (C^2 p^9) for c_s = 1, c_f = r, p = 1 directly from the
    3-body Lorentz-noninvariant phase space integral:
      Gamma = (1 / (2 E_p)) * (1 / 2!) * int d^3k / ((2pi)^3 2 E_k)
              * int d^3q1 / ((2pi)^3 2 E_1) * int d^3q2 / ((2pi)^3 2 E_2)
              * (2pi)^4 delta^3(p - k - q1 - q2) delta(E_p - E_k - E_1 - E_2) |M|^2
    with M = 4 C [E_p E_k - c_f^2 p.k] [E_1 E_2 - c_s^2 q1.q2],
    by integrating out q2 via delta^3 and integrating out |q1| via delta(E_p - E_k - E_1 - E_2)
    in the lab frame aligned with P = p - k.
    Notice: this NEVER uses the Lorentz-invariant two-body formula 1/(8pi c_s^3) or K(r).
    """
    rng = np.random.default_rng(seed)
    cf = r
    cs = 1.0
    # Sample k in [0, 1], z_k = cos(p, k) in [-1, 1], u1 = cos(P, q1) in [-1, 1]
    # Azimuthal integrals: phi_k gives 2*pi, phi_q1 (around P) gives 2*pi.
    k = rng.uniform(0.0, 1.0, size=n_mc)
    zk = rng.uniform(-1.0, 1.0, size=n_mc)
    u1 = rng.uniform(-1.0, 1.0, size=n_mc)

    # Energy and momentum transferred to the slow pair
    Omega = cf * (1.0 - k)
    P2 = 1.0 + k * k - 2.0 * k * zk
    P = np.sqrt(np.maximum(P2, 0.0))

    # Kinematic region Omega > cs * P
    mask = Omega > cs * P
    vals = np.zeros(n_mc, dtype=np.float64)

    Om = Omega[mask]
    Pm = P[mask]
    km = k[mask]
    zkm = zk[mask]
    u1m = u1[mask]

    # Solve Omega = cs*q1 + cs*sqrt(P^2 + q1^2 - 2 P q1 u1) for q1 > 0:
    # (Omega/cs - q1)^2 = P^2 + q1^2 - 2 P q1 u1
    # => q1 = (Omega^2/cs^2 - P^2) / (2 * (Omega/cs - P * u1))
    Om_s = Om / cs
    denom_q1 = 2.0 * (Om_s - Pm * u1m)
    q1 = (Om_s * Om_s - Pm * Pm) / denom_q1
    q2 = Om_s - q1
    # Verify q1 > 0 and q2 > 0 everywhere on mask
    assert np.all(q1 > 0) and np.all(q2 > 0)

    # Jacobian |d(E1 + E2)/dq1| = cs * (1 + (q1 - P u1)/q2) = cs * (Om_s - P u1) / q2
    jac = cs * (Om_s - Pm * u1m) / q2

    # Compute M directly from particle momenta without using Lorentz simplification:
    # E_p E_k - cf^2 p.k = cf^2 * k * (1 - zk)
    fac_fast = cf * cf * km * (1.0 - zkm)
    # q1 . q2 = q1 . (P - q1) = P q1 u1 - q1^2
    q1_dot_q2 = Pm * q1 * u1m - q1 * q1
    fac_slow = cs * cs * (q1 * q2 - q1_dot_q2)
    M_over_C = 4.0 * fac_fast * fac_slow

    # Phase space weight:
    # Initial 1/(2 E_p) = 1/(2 cf)
    # Identical slow pair: 1/2
    # d^3k / ((2pi)^3 2 E_k) = (2pi * k^2 dk dz_k) / ((2pi)^3 * 2 cf k) = k dk dz_k / (8 pi^2 cf)
    # d^3q1 / ((2pi)^3 2 E_1 2 E_2) * (2pi)^4 * (1/jac)
    #   = (2pi * q1^2 du1) / ((2pi)^3 * 4 cs^2 q1 q2) * (2pi)^4 / jac
    #   = 2 pi^2 * q1 * du1 / (4 cs^2 q2 * jac)
    # Wait: let's keep exact powers of (2pi) explicitly!
    # Total (2pi) factors: (2pi)^4 from delta^4 * (2pi) from phi_k * (2pi) from phi_q1 / (2pi)^9 = 1 / (2pi)^3.
    # Other factors: (1/(2 cf)) * (1/2) * (k^2 / (2 cf k)) * (q1^2 / (4 cs^2 q1 q2)) / jac
    # Integration volume of (k, zk, u1) in [0,1]x[-1,1]x[-1,1] is 1 * 2 * 2 = 4.
    integrand = (
        (1.0 / (2.0 * cf))
        * 0.5
        * (1.0 / ((2.0 * np.pi) ** 3))
        * (km / (2.0 * cf))
        * (q1 / (4.0 * cs * cs * q2))
        * (1.0 / jac)
        * (M_over_C ** 2)
    )
    vals[mask] = integrand * 4.0  # multiply by sampling box volume

    mean = float(np.mean(vals))
    se = float(np.std(vals, ddof=1) / math.sqrt(n_mc))
    # Analytic K(r) for comparison
    K_exact = 4.0 * (r - 1.0) ** 5 * (11 * r**5 + 121 * r**4 + 462 * r**3 + 242 * r**2 + 55 * r + 5) / (1155.0 * (r + 1.0) ** 6)
    gamma_analytic = r * r * K_exact / (256.0 * np.pi ** 3)
    z_score = abs(mean - gamma_analytic) / se if se > 0 else 0.0
    return {
        "r": r,
        "gamma_mc_direct": mean,
        "mc_se": se,
        "gamma_analytic": gamma_analytic,
        "rel_diff": abs(mean - gamma_analytic) / gamma_analytic,
        "z_score": z_score,
        "acceptance_frac": float(np.mean(mask)),
    }


def compute_oneloop_p4_dispersion(lam, kap, v, c, n_quad: int = 160) -> list:
    """In Euclidean signature, the one-loop inverse propagator of pi_a is
      Gamma^(2)_a(p0, p) = p0^2 + c_a^2 p^2 + Sigma_a(p0, p)
    where (with loop momentum routed on the Goldstone line D_a(k) and external p on radial G(k+p)):
      Sigma_a(p0, p) = Sigma_a(0, 0) - 4 int d^4k/(2pi)^4 g_a^T [G(k+p) - G(k)] g_a / D_a(k)
    and Sigma_a(0, 0) = 0 by the exact Ward identity proven in Part 2!

    Expanding G(k+p) in powers of p0 and |p| up to 4th order (after 3D angular averaging over p_hat):
      Sigma_a(p0, p) = dZt p0^2 + dZx p^2 + A_tt p0^4 + A_tx p0^2 p^2 + A_xx p^4 + O(p^6).

    Continue to Minkowski signature p0 = -i omega (so p0^2 = -omega^2, p0^4 = +omega^4):
      -omega^2 (1 + dZt) + (c_a^2 + dZx) p^2 + A_tt omega^4 - A_tx omega^2 p^2 + A_xx p^4 = 0.
    Solve perturbatively at one loop with omega = c_a,ren p + gamma_a p^3:
      -2 c_a gamma_a p^4 + (A_tt c_a^4 - A_tx c_a^2 + A_xx) p^4 = 0
      =>  gamma_a = (A_tt c_a^4 - A_tx c_a^2 + A_xx) / (2 c_a).

    KINEMATICS ONLY IF THE PHYSICAL LOW-ENERGY DISPERSION RETAINS CURVATURE:
      If gamma_a > 0 (superlinear/convex dispersion omega(p) = c p + gamma p^3), collinear 1 -> 3
      same-sector decay pi_a -> 3 pi_a is KINEMATICALLY ALLOWED!
      If gamma_a < 0 (sublinear/concave dispersion), same-sector 1 -> 3 decay is FORBIDDEN!

    We compute A_tt, A_tx, A_xx by exact 4th-order Taylor expansion of G(k+p) using matrix
    resolvent series G(k+p) = G - G dK G + G dK G dK G - ... (zero finite-difference noise!).
    """
    H = 2 * np.array([[lam[0] * v[0] ** 2, kap * v[0] * v[1]], [kap * v[0] * v[1], lam[1] * v[1] ** 2]])
    assert np.linalg.eigvalsh(H).min() > 0
    Smat = np.diag(np.array(c) ** 2)
    I2 = np.eye(2)

    u, w = leggauss(n_quad)
    z = (u + 1) / 2
    w = w / 2
    rr = z / (1 - z)
    wr = w / (1 - z) ** 2
    th = (u + 1) * np.pi / 2
    wt = w * np.pi
    k0 = rr[:, None] * np.cos(th)[None, :]
    kmag = rr[:, None] * np.sin(th)[None, :]
    k02 = k0 * k0
    ksq = kmag * kmag

    G = np.linalg.inv(k02[:, :, None, None] * I2 + ksq[:, :, None, None] * Smat + H)
    measure = (wr[:, None] * wt[None, :]) * (rr[:, None] ** 3 * np.sin(th)[None, :] ** 2) / (4 * np.pi ** 3)

    # Helper to compute coefficient of eps_0^a eps_x^b in G(k0 + eps_0, k + eps_x e_z)
    # averaged over cos(alpha) = k_hat . e_z in [-1, 1]!
    # Notice: dK = (2 k0 eps_0 + eps_0^2) I + (2 k mu eps_x + eps_x^2) S, where mu = cos(alpha).
    # Because G, I, S are 2x2 matrices and we need exact 4th order in (eps_0, eps_x):
    # Let a1 = 2 k0 I, a2 = I (for eps_0), b1 = 2 k mu S, b2 = S (for eps_x).
    # In fact, averaging over mu in [-1, 1] is EXACT with 3-point Gauss-Legendre in mu
    # because the degree in mu is at most 4 (polynomial of degree <= 4 is integrated EXACTLY
    # by 3-point Gauss-Legendre, since 2*3-1 = 5 >= 4)!
    # Let's use 4-point Gauss-Legendre in mu (exact up to degree 7) for total safety.
    mu_pts, mu_wts = leggauss(4)
    mu_wts = mu_wts / 2.0  # normalized average (1/2) int_{-1}^1 dmu

    # Expand G(k+p) = sum_{n=0}^4 (-1)^n G (dK G)^n, collecting coefficients of:
    #   eps_0^2, eps_x^2, eps_0^4, eps_0^2 eps_x^2, eps_x^4.
    # Let's build exact monomial matrices directly!
    G2 = G @ G
    G3 = G2 @ G
    G4 = G3 @ G
    G5 = G4 @ G

    # 1) eps_0^2: -G^2 + 4 k0^2 G^3
    C_02 = -G2 + 4 * k02[:, :, None, None] * G3
    # 2) eps_0^4: +G^3 - 12 k0^2 G^4 + 16 k0^4 G^5
    C_04 = G3 - 12 * k02[:, :, None, None] * G4 + 16 * (k02 * k02)[:, :, None, None] * G5

    # For x-dependent terms, use exact mu-averaging over the 4 Gauss-Legendre nodes:
    # Let A1 = 2 k0 I (scalar 2 k0), A2 = I, B1 = (2 k mu) S, B2 = S.
    # Define X = G @ S.
    X = G @ Smat
    # Precompute chains of G and X:
    # For eps_x^2: -G S G + (2 k mu)^2 G S G S G -> avg(mu^2) = 1/3
    GSG = X @ G
    GSGSG = X @ GSG
    C_x2 = -GSG + (4.0 / 3.0) * ksq[:, :, None, None] * GSGSG

    # For eps_x^4:
    # From n=2: (B2)^2 -> + G S G S G
    # From n=3: 3 permutations of (B2, B1, B1) -> - 3 * (4 k^2 mu^2) G S G S G S G
    # From n=4: (B1)^4 -> + (16 k^4 mu^4) G S G S G S G S G
    # Since all B1, B2 are scalar multiples of S, ALL permutations of (B2, B1, B1) are identical!!
    # avg(mu^2) = 1/3, avg(mu^4) = 1/5!
    GS3G = X @ GSGSG
    GS4G = X @ GS3G
    C_x4 = GSGSG - 4.0 * ksq[:, :, None, None] * GS3G + (16.0 / 5.0) * (ksq * ksq)[:, :, None, None] * GS4G

    # For eps_0^2 eps_x^2:
    # Note G and S do NOT commute when c1 != c2 and kappa != 0! So preserve exact matrix order!
    # Terms giving eps_0^2 eps_x^2:
    # n=2 (+): (A2, B2) + (B2, A2) = G (I G S + S G I) G = G^2 S G + G S G^2
    T_n2 = (G2 @ Smat @ G) + (G @ Smat @ G2)
    # n=3 (-): permutations of (A2, B1, B1) [3 perms] + permutations of (A1, A1, B2) [3 perms]
    #   (A2, B1, B1) with avg(mu^2)=1/3 -> coeff 4/3 k^2:
    #     G I G S G S G + G S G I G S G + G S G S G I G
    P_abb = (G2 @ Smat @ GSG) + (GSG @ G @ Smat @ G) + (GSGSG @ G)
    #   (A1, A1, B2) -> coeff 4 k0^2:
    #     G I G I G S G + G I G S G I G + G S G I G I G
    P_aab = (G3 @ Smat @ G) + (G2 @ Smat @ G2) + (G @ Smat @ G3)
    T_n3 = -(4.0 / 3.0) * ksq[:, :, None, None] * P_abb - 4.0 * k02[:, :, None, None] * P_aab
    # n=4 (+): all 6 permutations of (A1, A1, B1, B1), coeff (4 k0^2)(4 k^2 / 3) = (16/3) k0^2 k^2:
    #   AABB: G I G I G S G S G = G3 S G S G
    #   ABAB: G I G S G I G S G = G2 S G2 S G
    #   ABBA: G I G S G S G I G = G2 S G S G2
    #   BAAB: G S G I G I G S G = G S G3 S G
    #   BABA: G S G I G S G I G = G S G2 S G2
    #   BBAA: G S G S G I G I G = G S G S G3
    P_aabb = (
        (G3 @ Smat @ GSG)
        + (G2 @ Smat @ G2 @ Smat @ G)
        + (G2 @ Smat @ G @ Smat @ G2)
        + (G @ Smat @ G3 @ Smat @ G)
        + (G @ Smat @ G2 @ Smat @ G2)
        + (GSGSG @ G2)
    )
    T_n4 = (16.0 / 3.0) * (k02 * ksq)[:, :, None, None] * P_aabb
    C_02x2 = T_n2 + T_n3 + T_n4

    # Check the coefficients at one interior grid point with direct floating-point inversion.
    # Pick an interior grid point (i0, j0) and check Taylor series of avg_mu G(k+p):
    i0, j0 = n_quad // 2, n_quad // 3
    k0_t, km_t = float(k0[i0, j0]), float(kmag[i0, j0])
    def avg_G(e0, ex):
        acc = np.zeros((2, 2))
        for mu, wm in zip(mu_pts, mu_wts):
            K = ((k0_t + e0) ** 2) * I2 + (km_t**2 + 2 * km_t * ex * mu + ex**2) * Smat + H
            acc += wm * np.linalg.inv(K)
        return acc
    # Real symmetric finite-step check (not complex-step or high precision).
    e = 1e-2
    G_00 = avg_G(0.0, 0.0)
    G_e0 = 0.5 * (avg_G(e, 0.0) + avg_G(-e, 0.0)) - G_00
    G_ex = 0.5 * (avg_G(0.0, e) + avg_G(0.0, -e)) - G_00
    G_ee = 0.25 * (avg_G(e, e) + avg_G(e, -e) + avg_G(-e, e) + avg_G(-e, -e)) - G_00
    approx_e0 = e**2 * C_02[i0, j0] + e**4 * C_04[i0, j0]
    approx_ex = e**2 * C_x2[i0, j0] + e**4 * C_x4[i0, j0]
    approx_ee = e**2 * (C_02[i0, j0] + C_x2[i0, j0]) + e**4 * (C_04[i0, j0] + C_02x2[i0, j0] + C_x4[i0, j0])
    assert np.max(np.abs(G_e0 - approx_e0)) < 1e-10
    assert np.max(np.abs(G_ex - approx_ex)) < 1e-10
    assert np.max(np.abs(G_ee - approx_ee)) < 1e-10

    out = []
    for i in range(2):
        g = H[:, i] / (2 * v[i])
        den = k02 + c[i] ** 2 * ksq
        def integrate_mat(M):
            return float(-4.0 * np.sum(measure * np.einsum("i,abij,j->ab", g, M, g) / den))
        dZt = integrate_mat(C_02)
        dZx = integrate_mat(C_x2)
        Att = integrate_mat(C_04)
        Atx = integrate_mat(C_02x2)
        Axx = integrate_mat(C_x4)
        # Minkowski on-shell O(p^4) coefficient in -omega^2 + c^2 p^2 + (Att c^4 - Atx c^2 + Axx) p^4 = 0:
        on_shell_p4 = Att * (c[i] ** 4) - Atx * (c[i] ** 2) + Axx
        gamma_p3 = on_shell_p4 / (2.0 * c[i])
        out.append({
            "sector": i + 1,
            "tree_c": c[i],
            "delta_Zt": dZt,
            "delta_Zx": dZx,
            "delta_c2": dZx - c[i] ** 2 * dZt,
            "A_tt": Att,
            "A_tx": Atx,
            "A_xx": Axx,
            "on_shell_p4_coeff": on_shell_p4,
            "gamma_p3_coeff": gamma_p3,
        })
    return out


NAMES = ("delta_Zt", "delta_Zx", "A_tt", "A_tx", "A_xx")
TOL = 2e-13
BENCHMARK = {"lambda": [0.1, 0.2], "v": [1.0, 1.0], "kappa": 0.03, "speeds": [2.0, 1.0]}
RECHECK_CASES = (32, 10), (64, 20), (96, 32)  # nodes per axis, highest power of H_ab^2


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def nodes(n):
    x, w = roots_legendre(n)
    return (x + 1) / 2, w / 2


class FeynmanBubble:
    """One external sector; h_a, h_b, h_ab are Hessian entries (mass squared)."""

    def __init__(self, h_a, h_b, h_ab, c_a, c_b, v_a, n_grid):
        self.ha, self.hb, self.hab = h_a, h_b, h_ab
        self.sa, self.sb, self.va = c_a**2, c_b**2, v_a
        self.rho = h_ab**2 / (h_a * h_b)
        check(h_a > 0 and h_b > 0 and self.rho < 1, "positive radial Hessian required")
        check(c_a > 0 and c_b > 0 and v_a > 0, "positive speeds and vev required")
        self.t, self.w = nodes(n_grid)
        self.T, self.U = self.t[:, None], self.t[None, :]
        self.W = self.w[:, None] * self.w[None, :]

    def scalar_derivatives(self, m, n):
        # J_{m,n} = ∫(D A^m B^n)^(-1); array returns its p^2, p^4 coefficients,
        # with 1/(16 π²) factored out. Use t=x+y, u=y/t; the t factors cancel.
        if m and n:
            t, u = self.T, self.U
            w = self.W * (1 - u)**(m-1) * u**(n-1)
        else:
            t, u, w = self.t, float(not m), self.w
        vbar = self.sa + t * u * (self.sb - self.sa)
        mu = (1 - u) * self.ha + u * self.hb
        ell_t = 1 - t
        ell_x = ell_t * self.sa * ((1 - u) * self.sa + u * self.sb) / vbar
        comb = math.comb(m+n-2, m-1) * (m+n-1) if m and n else 1
        weight = comb * w / vbar**1.5 / mu**(m+n)
        weight4 = (m+n) * weight / (2 * mu)
        return np.array((-np.sum(weight * ell_t), -np.sum(weight * ell_x),
                         np.sum(weight4 * ell_t**2), 2*np.sum(weight4 * ell_t * ell_x),
                         np.sum(weight4 * ell_x**2)))

    def coefficients(self, n_terms):
        ha, h2, sa = self.ha, self.hab**2, self.sa
        terms = [ha**2 * self.scalar_derivatives(1, 0)]
        if h2:
            for n in range(1, n_terms+1):
                terms.append(h2**n * (self.scalar_derivatives(n-1, n)
                                      - 2*ha*self.scalar_derivatives(n, n)
                                      + ha**2*self.scalar_derivatives(n+1, n)))
        zt, zx, att, atx, axx = (-1 / (16*math.pi**2*self.va**2)) * np.sum(terms, axis=0)
        result: dict[str, float] = dict(zip(NAMES, map(float, (zt, zx, att, atx, axx))))
        result["delta_c2"] = zx - sa*zt
        result["B_from_offshell_coefficients"] = att*sa**2 - atx*sa + axx
        result["B_sign_definite_integral"] = self.onshell_sign_definite()
        result["gamma_p3"] = result["B_sign_definite_integral"] / (2 * math.sqrt(sa))
        return result

    def onshell_sign_definite(self):
        """Exact reduction after two integrations by parts and binomial resummation."""
        t, u = self.T, self.U
        ds = self.sb - self.sa
        if self.hab == 0 or ds == 0:
            return 0.0
        mu = (1-u)*self.ha + u*self.hb
        q = 4*self.hab**2*(1-u)*u/mu**2
        # Rationalized (1-q)^(-1/2)-1, nonnegative without subtraction noise.
        wroot = np.sqrt(1-q)
        factor = q / (wroot*(1+wroot))
        integ = np.sum(self.W * t**2*u*(1-t)**2 * factor / (self.sa+t*u*ds)**3.5)
        return float(-3*self.sa**2*ds**2*integ / (16*math.pi**2*self.va**2))


def compute_cases(frozen):
    cases = []
    masses = 2 * np.array(BENCHMARK["lambda"]) * np.array(BENCHMARK["v"])**2
    for row in frozen["oneloop_p4_dispersion"]:
        c, kap = row["speeds"], row["kappa"]
        v = BENCHMARK["v"]
        control = "decoupled" if kap == 0 else "equal_speeds" if c[0] == c[1] else None
        sectors = []
        for i in range(2):
            j = 1-i
            vals = [FeynmanBubble(masses[i], masses[j], 2*kap*v[i]*v[j], c[i], c[j], v[i], n)
                    .coefficients(k) for n, k in RECHECK_CASES]
            hi = vals[-1]
            errors = [max(abs(a[key]-b[key]) for key in hi) for a,b in zip(vals, vals[1:])]
            ref = row["sectors"][i]
            a1_diff = {key: hi[key]-ref[key] for key in (*NAMES, "delta_c2")}
            a1_diff["B"] = hi["B_sign_definite_integral"]-ref["on_shell_p4_coeff"]
            a1_diff["gamma_p3"] = hi["gamma_p3"]-ref["gamma_p3_coeff"]
            check(max(errors) < TOL, f"independent convergence: {kap}, {c}, {i}: {errors}")
            check(max(map(abs, a1_diff.values())) < TOL, f"A1 mismatch: {kap}, {c}, {i}: {a1_diff}")
            b = hi["B_sign_definite_integral"]
            check(abs(b-hi["B_from_offshell_coefficients"]) < TOL, "two independent projections disagree")
            if control:
                # Common-speed rescaling or the decoupled propagator gives an exact integrated result.
                sa = c[i]**2
                at_exact = -1/(96*math.pi**2*c[i]**3*v[i]**2)
                zt_exact = masses[i]/(32*math.pi**2*c[i]**3*v[i]**2)
                exact = (zt_exact, sa*zt_exact, at_exact, 2*sa*at_exact, sa**2*at_exact)
                check(b == 0 and max(abs(hi[k]-value) for k,value in zip(NAMES, exact)) < TOL,
                      f"analytic Lorentz null check: {control}, {i}")
            else:
                check(b < 0, "negative definite sign")
            sectors.append({"sector": i+1, **hi, "grid_and_series_differences": errors, "A2_minus_A1": a1_diff})
        cases.append({"kappa": kap, "speeds": c, "analytic_null": control, "sectors": sectors})
    bench = next(case for case in cases if case["kappa"] == BENCHMARK["kappa"] and case["speeds"] == BENCHMARK["speeds"])
    minus = next(case for case in cases if case["kappa"] == -BENCHMARK["kappa"] and case["speeds"] == BENCHMARK["speeds"])
    for plus, neg in zip(bench["sectors"], minus["sectors"]):
        check(all(plus[k] == neg[k] for k in (*NAMES, "B_sign_definite_integral")), "κ parity")
    return cases, bench


def benchmark_thresholds(bench):
    result = []
    for c, row in zip(bench["speeds"], bench["sectors"]):
        b = row["B_sign_definite_integral"]
        d_star = -b
        samples = []
        for fact, label in [(0.0, "NEGATIVE"), (0.99, "NEGATIVE"), (1.0, "ZERO_AT_ORDER"), (1.01, "POSITIVE")]:
            add = fact*d_star
            gamma = (add+b)/(2*c)
            check((gamma < 0 if fact < 1 else gamma == 0 if fact == 1 else gamma > 0), "threshold sign")
            samples.append({"d_over_threshold": fact, "d": add, "gamma_p3": gamma, "sign": label})
        zt = 1+row["delta_Zt"]
        u2 = (c*c+row["delta_Zx"])/zt
        threshold_resummed = -((row["A_tt"]*u2-row["A_tx"])*u2+row["A_xx"])
        result.append({"sector": row["sector"], "branch": "fast" if c == max(bench["speeds"]) else "slow",
                       "d_xx_star_strict_1loop": d_star, "gamma_addition_star_strict_1loop": d_star/(2*c),
                       "d_xx_star_using_resummed_1loop_polynomial_not_higher_order_prediction": threshold_resummed,
                       "unit_d_xx": "mass^-2", "samples": samples})
    return result


