#!/usr/bin/env python3
"""
Generate five publication-grade vector PDF figures for v4.1:
  "Does Low-Energy Physics Force a Single Light Cone?" (Junzhou Chen)

v4.1 figure scope: trajectories are finite-range illustrations; panels report
model-specific coefficients and must not be read as basin or universality proofs.

Unified Okabe-Ito colorblind-safe palette & serif/Computer Modern math typography.
"""
import argparse
import hashlib
import json
import math
import platform
from pathlib import Path
import numpy as np
from scipy.integrate import quad, solve_ivp
import scipy
import matplotlib as mpl
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch, FancyArrowPatch

BLUE = "#0072B2"
VERM = "#D55E00"
GREEN = "#009E73"
PURPLE = "#7E3F8F"
DARK = "#1F2933"
GRAY = "#52606D"

mpl.rcParams.update({
    "font.family": "serif",
    "mathtext.fontset": "cm",
    "axes.linewidth": 0.9,
    "axes.edgecolor": DARK,
    "xtick.color": DARK,
    "ytick.color": DARK,
    "text.color": DARK,
    "xtick.direction": "in",
    "ytick.direction": "in",
    "xtick.top": True,
    "ytick.right": True,
    "legend.frameon": False,
})


def make_fig1_cones(out_path: Path):
    """Fig. 1: Nested light cones in (x, t) and Bros-Epstein negative-energy wedge in (p, E)."""
    c1, c2, v = 0.55, 1.00, 0.78
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 4.05), dpi=300)
    fig.subplots_adjust(wspace=0.28, left=0.07, right=0.97, bottom=0.14, top=0.87)

    x_lim, t_lim = 1.45, 1.35
    xs = np.linspace(-x_lim, x_lim, 400)
    t_outer = np.abs(xs) / c2
    t_inner = np.abs(xs) / c1
    ax1.fill_between(xs, t_outer, t_lim, where=(t_outer <= t_lim), color=VERM, alpha=0.09)
    ax1.fill_between(xs, t_inner, t_lim, where=(t_inner <= t_lim), color=BLUE, alpha=0.14)
    ax1.plot(xs, t_outer, color=VERM, lw=2.0, ls="-", label=r"Outer cone $c_\star = c_2$")
    ax1.plot(xs, -t_outer, color=VERM, lw=1.1, ls="-", alpha=0.45)
    ax1.plot(xs, t_inner, color=BLUE, lw=2.0, ls="--", label=r"Inner cone $c_1 < c_\star$")
    ax1.plot(xs, -t_inner, color=BLUE, lw=1.1, ls="--", alpha=0.45)
    ax1.axhline(0.0, color=DARK, lw=1.2)
    ax1.axvline(0.0, color=GRAY, lw=0.7, ls=":", alpha=0.6)
    ax1.text(0.84, 0.06, r"Cauchy slice $t=0$", fontsize=8.3, color=DARK)
    ax1.plot(xs, (v / c2**2) * xs, color=PURPLE, lw=1.6, ls="-.", label=r"Boosted slice ($c_1 < v < c_\star$)")
    ax1.annotate(r"Inner future", xy=(0.0, 1.06), xytext=(0.14, 1.06), ha="left", fontsize=8.4, color=BLUE,
                 bbox=dict(boxstyle="round,pad=0.16", fc="white", ec="none", alpha=0.88))
    ax1.annotate(r"Inter-cone shell", xy=(0.86, 1.02), ha="center", fontsize=8.0, color=VERM)
    ax1.set_xlim(-x_lim, x_lim)
    ax1.set_ylim(-0.78, t_lim)
    ax1.set_xlabel(r"Spatial coordinate $x$", fontsize=10.2)
    ax1.set_ylabel(r"Global time $t$", fontsize=10.2)
    ax1.set_title(r"(a) Nested cones & global Cauchy slice", fontsize=10.2, pad=8)
    leg1 = ax1.legend(loc="lower left", fontsize=7.8, frameon=True, facecolor="white", edgecolor="#CCCCCC", framealpha=0.98)
    leg1.set_zorder(10)
    ax1.set_xticks([])
    ax1.set_yticks([])

    p_lim, e_lim = 1.45, 1.40
    ps = np.linspace(-p_lim, p_lim, 400)
    ps_pos = np.linspace(0.0, p_lim, 300)
    ax2.fill_between(ps_pos, c1 * ps_pos, v * ps_pos, color=PURPLE, alpha=0.18, label=r"Boosted $E'_1 = E_1 - v p < 0$")
    ax2.plot(ps, c2 * np.abs(ps), color=VERM, lw=2.0, ls="-", label=r"$E_2 = c_\star |p|$")
    ax2.plot(ps, c1 * np.abs(ps), color=BLUE, lw=2.0, ls="--", label=r"$E_1 = c_1 |p|$")
    ax2.plot(ps, v * ps, color=PURPLE, lw=1.7, ls="-.", label=r"$E' = E - v p = 0$")
    ax2.axhline(0.0, color=DARK, lw=1.0)
    ax2.axvline(0.0, color=GRAY, lw=0.7, ls=":", alpha=0.6)
    p0 = 1.02
    ax2.scatter([p0], [c1 * p0], color=BLUE, s=38, zorder=6)
    ax2.annotate(
        r"On-shell $\phi_1$: $E_1 > 0$, $E'_1 < 0$",
        xy=(p0, c1 * p0), xytext=(0.14, -0.34), fontsize=8.0, color=PURPLE,
        bbox=dict(boxstyle="round,pad=0.16", fc="white", ec="none", alpha=0.92),
        arrowprops=dict(arrowstyle="-|>", color=PURPLE, lw=1.05, mutation_scale=11, connectionstyle="arc3,rad=0.18"),
    )
    ax2.text(-1.34, 1.18, r"Rest frame: $E_1, E_2 \geq 0$", fontsize=8.2, color=DARK)
    ax2.set_xlim(-p_lim, p_lim)
    ax2.set_ylim(-0.52, e_lim)
    ax2.set_xlabel(r"Momentum $p$", fontsize=10.2)
    ax2.set_ylabel(r"Energy $E$", fontsize=10.2)
    ax2.set_title(r"(b) Bros--Epstein boosted-positivity cost", fontsize=10.2, pad=8)
    leg2 = ax2.legend(loc="lower left", fontsize=7.5, frameon=True, facecolor="white", edgecolor="#CCCCCC", framealpha=0.98)
    leg2.set_zorder(10)
    ax2.set_xticks([])
    ax2.set_yticks([])

    fig.savefig(out_path, format="pdf")
    plt.close(fig)
    print(f"Saved {out_path.name}")


def make_fig2_rg(out_path: Path):
    """Fig. 2: Benchmark RG discontinuity (a) and noncommuting near-marginal crossover scaling (b)."""
    alpha1, B0, rho0, g0 = 0.25, 1.0, 2.0, 0.08
    A_fn = lambda rho: 0.5 * alpha1 * (rho - 1.0 / rho)
    B_fn = lambda rho: B0 * (1.0 + 0.15 * (np.log(rho)**2))

    lo, hi = 1.01, rho0
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        val, _ = quad(lambda r: B_fn(r) / (r * A_fn(r)), mid, rho0, epsabs=1e-12, epsrel=1e-12)
        if val > g0:
            lo = mid
        else:
            hi = mid
    rho_inf_zero = 0.5 * (lo + hi)

    l_max = 1.5e5
    l_eval = np.concatenate(([0.0], np.geomspace(1.0, l_max, 900)))
    cases = [
        (0.0,    r"$\delta = 0,\; B>0$ (quadratic marginal)", BLUE,  "-",  3),
        (+0.05,  r"$\delta = +0.05 > 0$ (irrelevant)",       VERM,  "--", 4),
        (-4e-4,  r"$\delta = -4\times 10^{-4} < 0$ (relevant)", GREEN, "-.", 5),
    ]

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.4, 4.15), dpi=300)
    fig.subplots_adjust(wspace=0.28, left=0.08, right=0.97, bottom=0.15, top=0.88)

    for delta, label, color, ls, zord in cases:
        def rhs(l, y):
            u, v = y
            rho, g = np.exp(u), np.exp(v)
            return [-A_fn(rho) * g**2, -delta - B_fn(rho) * g]
        sol = solve_ivp(rhs, (0.0, l_max), [np.log(rho0), np.log(g0)],
                        t_eval=l_eval, method="Radau", rtol=1e-10, atol=1e-12)
        rho_t = np.exp(sol.y[0])
        ax1.plot(sol.t[1:], rho_t[1:] - 1.0, color=color, ls=ls, lw=2.0, zorder=zord, label=label)
        if delta == 0.0:
            ax1.axhline(rho_inf_zero - 1.0, color=BLUE, ls=":", lw=1.0, alpha=0.75, zorder=2)
            ax1.scatter([l_max], [rho_inf_zero - 1.0], color=BLUE, s=36, zorder=6, marker="o")
            ax1.annotate(r"$\rho_\infty(0)-1 \approx 0.9725$", xy=(l_max, rho_inf_zero - 1.0),
                         xytext=(2.5e2, 0.72), fontsize=8.3, color=BLUE,
                         arrowprops=dict(arrowstyle="->", color=BLUE, lw=0.85, connectionstyle="arc3,rad=-0.12"))
        elif delta > 0.0:
            ax1.scatter([l_max], [rho_t[-1] - 1.0], color=VERM, s=34, zorder=6, marker="s")
        else:
            ax1.scatter([l_max], [rho_t[-1] - 1.0], color=GREEN, s=40, zorder=6, marker="v")
            ax1.annotate(r"Finite-$\ell$ endpoint; theorem gives $\rho_\infty=1$", xy=(l_max, rho_t[-1] - 1.0),
                         xytext=(4.5e2, 0.25), fontsize=8.3, color=GREEN,
                         arrowprops=dict(arrowstyle="->", color=GREEN, lw=0.85, connectionstyle="arc3,rad=0.12"))

    ax1.set_xscale("log")
    ax1.set_xlim(1.0, l_max * 1.45)
    ax1.set_ylim(-0.04, 1.08)
    ax1.set_xlabel(r"RG time $\ell = \ln(\Lambda/\mu)$", fontsize=10.2)
    ax1.set_ylabel(r"Speed mismatch $\rho(\ell) - 1$", fontsize=10.2)
    ax1.set_title(r"(a) Continuous finite-$\ell$ flows, discontinuous limit", fontsize=10.0, pad=8)
    ax1.legend(loc="lower left", fontsize=7.8, bbox_to_anchor=(0.01, 0.01))
    ax1.grid(True, alpha=0.22, lw=0.5)

    # Panel (b): Noncommuting near-marginal crossover scaling law (Corollary 3.3, m=2, p=2)
    # Constant-coefficient benchmark: g' = a g - B g^2, u' = -alpha u g^2, B=1, g0=0.50, alpha=0.50
    tau_grid = np.linspace(0.0, 2.5, 450)
    B_c, g0_c, alpha_c = 1.0, 0.50, 0.50
    u_plateau = math.exp(-alpha_c * g0_c / B_c)
    u_limit = np.exp(-alpha_c * (g0_c / B_c + tau_grid / B_c**2))
    ax2.plot(tau_grid, u_limit, color=DARK, lw=2.3, ls="-", zorder=3,
             label=r"Scaling limit $e^{-\alpha(g_0/B + \tau/B^2)}$")
    for a_val, col, ls, lab, zord in [
        (0.30,  VERM,   ":",  r"$|\delta| = 0.30$ ($\ell = \tau/|\delta|^2$)", 6),
        (0.10,  PURPLE, "--", r"$|\delta| = 0.10$", 5),
        (0.02,  GREEN,  "-.", r"$|\delta| = 0.02$", 4),
    ]:
        ells = tau_grid / (a_val**2)
        hs = a_val * ells
        u_vals = np.empty_like(tau_grid)
        for idx, h in enumerate(hs):
            if h == 0.0:
                u_vals[idx] = 1.0
            else:
                logden = h + math.log(B_c * g0_c / a_val + (1.0 - B_c * g0_c / a_val) * math.exp(-h))
                g_end = a_val / (B_c * (1.0 + (a_val / (B_c * g0_c) - 1.0) * math.exp(-h)))
                I_val = (a_val * logden / B_c + g0_c - g_end) / B_c
                u_vals[idx] = math.exp(-alpha_c * I_val)
        ax2.plot(tau_grid, u_vals, color=col, lw=1.8, ls=ls, zorder=zord, label=lab)

    ax2.axhline(u_plateau, color=BLUE, lw=1.1, ls=":", alpha=0.9, zorder=2)
    ax2.scatter([0.0], [u_plateau], color=BLUE, s=38, zorder=7)
    ax2.annotate(
        r"Marginal plateau $e^{-\alpha g_0 / B}$",
        xy=(0.04, u_plateau), xytext=(0.68, 0.89),
        fontsize=8.2, color=BLUE,
        arrowprops=dict(arrowstyle="->", color=BLUE, lw=0.9, connectionstyle="arc3,rad=0.14"),
    )
    ax2.text(1.12, 0.67, r"Boundary layer ($\tau = O(|\delta|)$)" + "\n" + r"$\to$ secondary decay on $\ell \sim |\delta|^{-2}$",
             fontsize=7.9, color=DARK,
             bbox=dict(boxstyle="round,pad=0.24", fc="white", ec=GRAY, alpha=0.94, lw=0.7))
    ax2.set_xlim(0.0, 2.5)
    ax2.set_ylim(0.18, 1.04)
    ax2.set_xlabel(r"Rescaled RG time $\tau = |\delta|^2 \ell$", fontsize=10.2)
    ax2.set_ylabel(r"Normalized log mismatch $u(\tau/|\delta|^2) / u_0$", fontsize=10.0)
    ax2.set_title(r"(b) Noncommuting near-marginal crossover ($m=2,p=2$)", fontsize=9.8, pad=8)
    ax2.legend(loc="lower left", fontsize=7.6, frameon=True, facecolor="white", edgecolor="#CCCCCC", framealpha=0.96)
    ax2.grid(True, alpha=0.22, lw=0.5)

    fig.savefig(out_path, format="pdf")
    plt.close(fig)
    print(f"Saved {out_path.name} (analytic rho_inf(0) = {rho_inf_zero:.6f})")


def make_fig3_dichotomy(out_path: Path):
    """Fig. 3: specified model flows and a coefficient-dependent scaling comparison."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.4, 4.15), dpi=300)
    fig.subplots_adjust(wspace=0.30, left=0.08, right=0.97, bottom=0.15, top=0.88)

    L_grid = np.linspace(-1.4, 1.4, 500)
    rho = np.exp(L_grid)
    diff_psi = 4.0 * (rho - 1.0) / (3.0 * rho * (rho + 1.0)**2)
    for N_val, col, ls, lab in [
        (2, BLUE, "-", r"Class I GNY ($N=2$): $\gamma_L/\tilde{g}^2 = 4/3$"),
        (4, GREEN, "--", r"Class I GNY ($N=4$): $\gamma_L/\tilde{g}^2 = 7/3$"),
        (8, PURPLE, "-.", r"Class I GNY ($N=8$): $\gamma_L/\tilde{g}^2 = 13/3$"),
    ]:
        beta_L = (N_val / 4.0) * (rho**-2 - 1.0) - diff_psi
        ax1.plot(L_grid, beta_L, color=col, ls=ls, lw=2.0, label=lab)

    ax1.axhline(0.0, color=VERM, lw=2.3, ls=":", label=r"Class II pure $\phi^4$: no 1-loop velocity vertex")
    ax1.axvline(0.0, color=DARK, lw=0.8, ls=":", alpha=0.6)
    ax1.scatter([0.0], [0.0], color=DARK, s=36, zorder=6)
    ax1.annotate(r"Synchronized ($\rho=1$)", xy=(0.0, 0.0), xytext=(0.24, 3.8),
                 fontsize=8.2, color=DARK,
                 arrowprops=dict(arrowstyle="->", color=DARK, lw=0.85, connectionstyle="arc3,rad=-0.12"))
    ax1.set_xlim(-1.4, 1.4)
    ax1.set_ylim(-5.5, 9.5)
    ax1.set_xlabel(r"Log speed mismatch $L = \ln(v_B / v_F)$", fontsize=10.2)
    ax1.set_ylabel(r"One-loop flow $\beta_L(\rho) / \tilde{g}^2$", fontsize=10.2)
    ax1.set_title(r"(a) Model-specific 1-loop velocity terms", fontsize=9.8, pad=8)
    ax1.legend(loc="upper right", fontsize=7.4)
    ax1.grid(True, alpha=0.22, lw=0.5)

    eps_grid = np.geomspace(1e-2, 0.8, 300)
    nu_I_N4 = np.full_like(eps_grid, 2.408319 / (7.0 / 15.0))
    nu_I_N8 = np.full_like(eps_grid, 2.428571 / (13.0 / 21.0))
    nu_II = 12.0 / eps_grid

    ax2.plot(eps_grid, nu_II, color=VERM, lw=2.3, ls="-", label=r"Class II pure $\phi^4$ ($n\neq 2$): $\nu(\epsilon) = \Theta(1/\epsilon)$")
    ax2.plot(eps_grid, nu_I_N4, color=GREEN, lw=2.1, ls="--", label=r"Class I GNY ($N=4$): $\nu(\epsilon) = \Theta(1)$")
    ax2.plot(eps_grid, nu_I_N8, color=PURPLE, lw=1.9, ls="-.", label=r"Class I GNY ($N=8$): $\nu(\epsilon) = \Theta(1)$")
    ax2.fill_between(eps_grid, 0.8, 8.0, color=GREEN, alpha=0.08)
    ax2.text(0.014, 1.15, r"Displayed leading coefficients only;" + "\n" + r"no basin claim",
             fontsize=7.7, color="#006B4F",
             bbox=dict(boxstyle="round,pad=0.25", fc="white", ec=GREEN, alpha=0.94, lw=0.8))
    ax2.annotate(
        r"Class II / Class I ratio grows" + "\n" + r"as $\epsilon \to 0$",
        xy=(0.032, 375.0), xytext=(0.013, 32.0),
        fontsize=7.9, color="#9C4200",
        bbox=dict(boxstyle="round,pad=0.22", fc="white", ec="none", alpha=0.90),
        arrowprops=dict(arrowstyle="->", color=VERM, lw=0.9, connectionstyle="arc3,rad=-0.15"),
    )

    ax2.set_xscale("log")
    ax2.set_yscale("log")
    ax2.set_xlim(1e-2, 1.0)
    ax2.set_ylim(0.8, 2.5e3)
    ax2.xaxis.set_major_locator(mpl.ticker.LogLocator(base=10.0, subs=(1.0,)))
    ax2.xaxis.set_minor_formatter(mpl.ticker.NullFormatter())
    ax2.set_xlabel(r"Dimensional parameter $\epsilon = 4 - d_{\mathrm{st}}$", fontsize=10.2)
    ax2.set_ylabel(r"Competition number $\nu(\epsilon) = |\lambda_{\mathrm{inst}}| / \gamma_L$", fontsize=10.0)
    ax2.set_title(r"(b) Conditional small-$\epsilon$ comparison", fontsize=9.8, pad=8)
    ax2.legend(loc="upper right", fontsize=7.3)
    ax2.grid(True, alpha=0.22, lw=0.5)

    fig.savefig(out_path, format="pdf")
    plt.close(fig)
    print(f"Saved {out_path.name}")


def make_fig4_rank(out_path: Path):
    """Fig. 4: Geometric diagram of the fixed-record principal-symbol rank drop at xi = e_1."""
    fig, ax = plt.subplots(figsize=(9.6, 3.7), dpi=300)
    ax.set_xlim(0, 10)
    ax.set_ylim(0, 4.2)
    ax.axis("off")

    box_in = FancyBboxPatch((0.12, 0.55), 3.02, 3.1, boxstyle="round,pad=0.12",
                            facecolor="#F4F6FA", edgecolor=DARK, lw=1.2)
    ax.add_patch(box_in)
    ax.text(1.63, 3.35, r"Symmetric momentum jet $p^{ij}$", ha="center", va="center",
            fontsize=10.1, fontweight="bold", color=DARK)
    ax.text(1.63, 2.85, r"At spatial covector $\xi = e_1$:", ha="center", va="center", fontsize=9.1)
    ax.text(1.63, 2.20, r"$p^{i1}$ ($D$ components): FIXED", ha="center", va="center",
            fontsize=8.9, color=BLUE,
            bbox=dict(boxstyle="round,pad=0.22", fc="#E8F3FA", ec=BLUE, lw=0.85))
    ax.text(1.63, 1.35, r"$p^{22}$ (transverse): VARIED", ha="center", va="center",
            fontsize=8.8, color=VERM,
            bbox=dict(boxstyle="round,pad=0.22", fc="#FDF0E8", ec=VERM, lw=0.85))
    ax.text(1.63, 0.78, r"$\mathrm{tr}\,p = p^{11} + p^{22} + \cdots + p^{DD}$", ha="center", va="center",
            fontsize=8.7, color=GRAY)

    box_top = FancyBboxPatch((4.2, 2.25), 5.5, 1.55, boxstyle="round,pad=0.12",
                             facecolor="#EDF8F4", edgecolor=GREEN, lw=1.3)
    ax.add_patch(box_top)
    ax.text(6.95, 3.52, r"Case 1: DeWitt ratio $d = a_\pi + (D-1)b_\pi = 0$  ($\lambda_K = 1$)",
            ha="center", va="center", fontsize=9.6, fontweight="bold", color="#006B4F")
    ax.text(6.95, 3.00, r"$S_\xi^i = p^{i1}, \qquad L_\xi^i = a_\pi S_\xi^i - d\,\xi^i \mathrm{tr}\,p = a_\pi p^{i1}$",
            ha="center", va="center", fontsize=9.5)
    ax.text(6.95, 2.50, r"Varying $p^{22}$ leaves $(S_\xi, L_\xi)$ UNCHANGED  $\Rightarrow$  $k = 0$ (rank $D$)",
            ha="center", va="center", fontsize=8.9, color="#006B4F")

    box_bot = FancyBboxPatch((4.2, 0.35), 5.5, 1.55, boxstyle="round,pad=0.12",
                             facecolor="#FDF3ED", edgecolor=VERM, lw=1.3)
    ax.add_patch(box_bot)
    ax.text(6.95, 1.62, r"Case 2: Non-DeWitt $d = a_\pi + (D-1)b_\pi \neq 0$  ($\lambda_K \neq 1$)",
            ha="center", va="center", fontsize=9.6, fontweight="bold", color="#9C4200")
    ax.text(6.95, 1.10, r"$S_\xi^i = p^{i1}, \qquad L_\xi^1 = a_\pi p^{11} - d\,(p^{11} + p^{22} + \cdots + p^{DD})$",
            ha="center", va="center", fontsize=9.4)
    ax.text(6.95, 0.60, r"Varying $p^{22}$ shifts $L_\xi^1$ at fixed $S_\xi$  $\Rightarrow$  $k = 1$ (rank $D+1$)",
            ha="center", va="center", fontsize=8.9, color="#9C4200")

    ax.add_patch(FancyArrowPatch((3.22, 2.55), (4.12, 3.00), arrowstyle="-|>", mutation_scale=14, lw=1.5, color=GREEN))
    ax.add_patch(FancyArrowPatch((3.22, 1.65), (4.12, 1.15), arrowstyle="-|>", mutation_scale=14, lw=1.5, color=VERM))

    fig.savefig(out_path, format="pdf", bbox_inches="tight")
    plt.close(fig)
    print(f"Saved {out_path.name}")


def make_fig5_decay(out_path: Path):
    """Fig. 5: Exact speed-ordered vacuum decay rates & IR width-to-energy suppression."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.4, 4.15), dpi=300)
    fig.subplots_adjust(wspace=0.30, left=0.08, right=0.97, bottom=0.15, top=0.88)

    r_left = np.linspace(0.50, 1.0, 400)
    rate_left = ((1.0 - r_left**2)**2) / (120.0 * r_left**3)
    r_right = np.linspace(1.0, 1.80, 400)
    beta = 1.0 / r_right
    rate_right = (2.0 / (15.0 * r_right**2)) * ((1.0 - beta)**2) * (3.0 * beta**2 + 9.0 * beta + 8.0) / (1.0 + beta)

    ax1.fill_between(r_left, 0, rate_left, color=PURPLE, alpha=0.13)
    ax1.fill_between(r_right, 0, rate_right, color=VERM, alpha=0.13)
    ax1.plot(r_left, rate_left, color=PURPLE, lw=2.2, ls="-", label=r"$h_{TT} \to \tilde\chi_a + \tilde\chi_a$ ($c_a < c_{\mathrm{T}}$)")
    ax1.plot(r_right, rate_right, color=VERM, lw=2.2, ls="--", label=r"$\tilde\chi_a \to \tilde\chi_a + h_{TT}$ ($c_a > c_{\mathrm{T}}$)")
    ax1.axvline(1.0, color=DARK, lw=1.0, ls=":")
    ax1.scatter([1.0], [0.0], color=DARK, s=42, zorder=6)
    ax1.annotate(r"$c_a = c_{\mathrm{T}}$: $\Gamma \propto (c_a - c_{\mathrm{T}})^2 = 0$", xy=(1.0, 0.002),
                 xytext=(0.64, 0.068), fontsize=8.2, color=DARK,
                 arrowprops=dict(arrowstyle="->", color=DARK, lw=0.85, connectionstyle="arc3,rad=-0.12"))
    ax1.set_xlim(0.48, 1.82)
    ax1.set_ylim(-0.005, 0.145)
    ax1.set_xlabel(r"Speed ratio $c_a / c_{\mathrm{T}}$", fontsize=10.2)
    ax1.set_ylabel(r"Normalized width $\Gamma / (G_{\mathrm{eff}} E^3 / c_{\mathrm{T}}^3)$", fontsize=10.0)
    ax1.set_title(r"(a) Exact speed-ordered decay channels", fontsize=10.1, pad=8)
    ax1.legend(loc="upper center", fontsize=7.9, bbox_to_anchor=(0.56, 0.99))
    ax1.grid(True, alpha=0.22, lw=0.5)

    E_over_M = np.geomspace(1e-4, 0.4, 500)
    r_ch = 1.25
    b_ch = 1.0 / r_ch
    pref_ch = (2.0 / (15.0 * r_ch**2)) * ((1.0 - b_ch)**2) * (3.0 * b_ch**2 + 9.0 * b_ch + 8.0) / (1.0 + b_ch)
    r_gd = 0.75
    pref_gd = ((1.0 - r_gd**2)**2) / (120.0 * r_gd**3)

    E_th = 0.015
    ax2.axvspan(1e-4, E_th, color=GREEN, alpha=0.11, zorder=1)
    ax2.axvline(E_th, color=GREEN, lw=1.4, ls="-.")
    ax2.text(E_th * 1.15, 2.5e-11, r"$E_{\mathrm{th}}$", fontsize=8.8, color="#006B4F", fontweight="bold")
    ax2.plot(E_over_M, pref_ch * E_over_M**2, color=VERM, lw=2.1, ls="--", label=r"Massless Cherenkov ($c_a/c_{\mathrm{T}}=1.25$)")
    ax2.plot(E_over_M, pref_gd * E_over_M**2, color=PURPLE, lw=2.1, ls="-", label=r"Massless $h_{TT}$ decay ($c_a/c_{\mathrm{T}}=0.75$)")
    ax2.text(2.4e-4, 4e-5, "Massive species:\n" + r"$\Gamma \equiv 0$ strictly" + "\n" + r"for $E < E_{\mathrm{th}}$",
             fontsize=8.2, color="#006B4F",
             bbox=dict(boxstyle="round,pad=0.28", fc="white", ec=GREEN, alpha=0.92, lw=0.85))
    ax2.text(3.2e-2, 4e-10, r"$\Gamma/E \propto G_{\mathrm{eff}} E^2 \to 0$" + "\n(distinct IR slopes survive)",
             fontsize=8.1, color=DARK)
    ax2.set_xscale("log")
    ax2.set_yscale("log")
    ax2.set_xlim(1e-4, 0.4)
    ax2.set_ylim(1e-11, 2e-2)
    ax2.set_xlabel(r"Dimensionless energy $E / M_{\mathrm{eff}}$  ($M_{\mathrm{eff}} \equiv G_{\mathrm{eff}}^{-1/2}$)", fontsize=9.8)
    ax2.set_ylabel(r"Relative width $\Gamma(E) / E$", fontsize=10.2)
    ax2.set_title(r"(b) IR vanishing $\Gamma/E \to 0$ & massive threshold", fontsize=10.1, pad=8)
    ax2.legend(loc="upper left", fontsize=7.6)
    ax2.grid(True, alpha=0.22, lw=0.5)

    fig.savefig(out_path, format="pdf")
    plt.close(fig)
    print(f"Saved {out_path.name}")


def main():
    parser = argparse.ArgumentParser(description="Regenerate the five legacy illustrations in a separate directory.")
    parser.add_argument("--outdir", type=Path, required=True, help="New output directory; must not exist yet.")
    args = parser.parse_args()
    base = args.outdir
    base.mkdir(parents=True, exist_ok=False)
    (base / 'run_metadata.json').write_text(json.dumps({'python': platform.python_version(), 'numpy': np.__version__, 'scipy': scipy.__version__, 'matplotlib': mpl.__version__, 'baseline_generator_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}, indent=2) + '\n')
    make_fig1_cones(base / "fig1_nested_cones_bros_epstein.pdf")
    make_fig2_rg(base / "fig2_rg_discontinuity.pdf")
    make_fig3_dichotomy(base / "fig3_class_dichotomy.pdf")
    make_fig4_rank(base / "fig4_rank_drop_geometry.pdf")
    make_fig5_decay(base / "fig5_speed_ordered_decay.pdf")


if __name__ == "__main__":
    main()