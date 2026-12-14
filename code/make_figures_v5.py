# /// script
# requires-python = ">=3.11"
# dependencies = ["matplotlib==3.11.2", "numpy==2.5.5"]
# ///
"""Draw the new v5 vector figures from the staged data and analytic formulas.

From the bundle root: uv run --no-project code/make_figures_v5.py
Use --outdir to redraw outside the manuscript. The baseline PDFs are never written.
"""
from __future__ import annotations

import argparse
import csv
import hashlib
import json
import math
import platform
from datetime import datetime, timezone
from pathlib import Path
from tempfile import TemporaryDirectory

import matplotlib as mpl

mpl.use('Agg')
import matplotlib.pyplot as plt
import numpy as np

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / 'data' / 'figures'
MANUSCRIPT_FIGURES = ROOT / 'manuscript' / 'figures'
BLUE, ORANGE, GREEN, GRAY = '#0072B2', '#D55E00', '#007E5B', '#53575B'
COLORS = (BLUE, ORANGE, GREEN)
MARKERS = ('o', 's', '^')
SINGLE = (4.05, 2.75)
DOUBLE = (6.38, 2.72)
PDF_METADATA = {
    'Creator': 'Matplotlib',
    'CreationDate': datetime(2000, 1, 1, tzinfo=timezone.utc),
    'ModDate': datetime(2000, 1, 1, tzinfo=timezone.utc),
}

mpl.rcParams.update({
    'font.family': 'DejaVu Serif', 'mathtext.fontset': 'dejavuserif',
    'font.size': 9, 'axes.labelsize': 9, 'axes.titlesize': 9,
    'legend.fontsize': 8, 'legend.frameon': False,
    'xtick.labelsize': 8, 'ytick.labelsize': 8,
    'axes.spines.top': False, 'axes.spines.right': False,
    'axes.linewidth': .75, 'lines.linewidth': 1.35,
    'pdf.fonttype': 42,
})


def check(ok, message):
    if not ok:
        raise RuntimeError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def load(name):
    return json.loads((DATA / name).read_text(encoding='utf-8'))


def csv_rows(name):
    with (DATA / name).open(newline='', encoding='utf-8') as source:
        return list(csv.DictReader(source))


def values(rows, key):
    return np.array([float(row[key]) for row in rows])


def panel(ax, title):
    ax.set_title(title, loc='left', fontweight='bold', pad=6)


def save(fig, dest):
    fig.savefig(dest, metadata=PDF_METADATA)
    plt.close(fig)


def goldstone(dest):
    data = load('goldstone_matching.json')
    cf, cs = data['benchmark']['speeds']
    r = cf / cs
    check(r > 1 and cs > 0, 'Goldstone speeds are not ordered')
    check(data['summary']['corrected_null_labels'] == 4, 'Expected exact null controls')
    fig, (ax, bx) = plt.subplots(1, 2, figsize=DOUBLE, layout='constrained')
    d = np.linspace(0, 1.75e-5, 300)
    ax.axhline(0, color=GRAY, lw=.8)
    for b, velocity, color, marker, ls in zip(data['branches'], (cf, cs), COLORS, MARKERS, ('-', '--')):
        dstar = b['d_xx_star_strict_1loop']
        check(0 < dstar < d[-1], 'Threshold outside visible interval')
        check(math.isclose(dstar / (2*velocity), b['gamma_addition_star_strict_1loop'], rel_tol=1e-13),
              'Mismatch between one-loop threshold and gamma')
        ax.plot(1e5*d, 1e6*(d-dstar)/(2*velocity), ls, color=color, label=b['branch'])
        ax.plot(1e5*dstar, 0, marker=marker, color=color, ms=4, clip_on=False)
        offset = (9, -11) if b['branch'] == 'fast' else (-10, 9)
        ax.annotate(fr'$d^*_{b["branch"][0]}$', (1e5*dstar, 0), xytext=offset,
                    textcoords='offset points', ha='center', va='center', color=color)
    ax.set(xlabel=r'$d$ ($10^{-5}$ mass$^{-2}$)', ylabel=r'$\gamma$ ($10^{-6}$ mass$^{-2}$)',
           xlim=(0, 1.75), ylim=(-4.2, 5.8))
    ax.legend(loc='upper left', ncol=2, handlelength=1.5, columnspacing=1.0)
    panel(ax, '(a) One-loop curvature')

    xc = (r-1)/(r+1)
    x = np.unique(np.r_[np.linspace(0, 1, 500), xc])
    A = (r*r-1)*(1-x)**2
    top = np.minimum(4*x, A)
    bx.fill_between(x, 0, top, facecolor='#CFE8F5', edgecolor='none')
    bx.plot(x, 4*x, '--', lw=1.0, color=GRAY)
    bx.plot(x, A, ':', lw=1.2, color=ORANGE)
    bx.plot(x[x <= xc], top[x <= xc], '-', color=GRAY)
    bx.plot(x[x >= xc], top[x >= xc], '-', color=ORANGE)
    bx.annotate(r'$4x$', (.41, 1.64), xytext=(.35, 1.81), color=GRAY)
    bx.annotate(r'$A$', (.61, A[np.argmin(abs(x-.61))]), xytext=(.67, .60), color=ORANGE,
                arrowprops={'arrowstyle': '-', 'color': ORANGE, 'lw': .7})
    bx.text(.35, .36, 'exchange\nallowed', ha='center', va='center', color='#123550', fontsize=8.5)
    bx.set(xlabel=r'$x=k/p$', ylabel=r'$\Delta=2x(1-z)$', xlim=(0, 1), ylim=(0, 1.98))
    panel(bx, '(b) Open cross-channel phase space')

    for row in csv_rows('goldstone_rate.csv'):
        rr = float(row['speed_ratio'])
        polynomial = 11*rr**5 + 121*rr**4 + 462*rr**3 + 242*rr**2 + 55*rr + 5
        K = 4*(rr-1)**5*polynomial/(1155*(rr+1)**6)
        check(math.isclose(K, float(row['K_exact']), rel_tol=2e-13), 'Rate reference mismatch')
        check(math.isclose(K, float(row['K_angle']), rel_tol=3e-8), 'Rate quadrature mismatch')
    save(fig, dest)


def nonlinear(dest):
    rows = csv_rows('nonlinear_crossover.csv')
    groups = sorted({(int(i['m']), int(i['p'])) for i in rows})
    fig, ax = plt.subplots(figsize=SINGLE, layout='constrained')
    for (m, p), color, mark in zip(groups, COLORS, MARKERS, strict=True):
        group = sorted((i for i in rows if (int(i['m']), int(i['p'])) == (m,p)), key=lambda i: float(i['a']))
        a, err = values(group, 'a'), values(group, 'max_abs_L_error')
        check(np.all(a > 0) and np.all(err > 0) and err[0] < err[-1], 'Nonlinear sample envelope mismatch')
        ax.loglog(a, err, marker=mark, color=color, ms=4, label=fr'$({m},{p})$')
    ax.set(xlabel=r'Relevance parameter $a$', ylabel=r'Sampled max of $|L_a-\Lambda|$')
    ax.legend(title=r'$(m,p)$', loc='upper left')
    save(fig, dest)


def records(dest):
    rows = sorted(csv_rows('finite_record_examples.csv'), key=lambda i: int(i['jet_order']))
    m, gap, n = (values(rows, k) for k in ('jet_order', 'gap', 'sectors'))
    check(np.array_equal(m, np.arange(9)) and np.all(gap > 0), 'Record witness grid mismatch')
    fig, ax = plt.subplots(figsize=SINGLE, layout='constrained')
    ax.plot(m, gap, ls=':', color=BLUE, marker='o', ms=4)
    for x, y, count in zip(m, gap, n, strict=True):
        ax.annotate(f'{count:.0f}', (x,y), xytext=(0,7), textcoords='offset points',
                    ha='center', va='bottom', fontsize=8)
    ax.set(xlabel=r'Record jet order $m$', ylabel='Normalized response gap',
           xticks=m.astype(int), ylim=(0, .57), xlim=(-.48, 8.48))
    ax.text(.98, .95, 'Labels: number of sectors', transform=ax.transAxes, ha='right', va='top', fontsize=8)
    save(fig, dest)


def cut_edges(dest):
    gs = csv_rows('goldstone_slow_cut.csv')
    tt = csv_rows('tt_cut.csv')
    fig, ax = plt.subplots(figsize=SINGLE, layout='constrained')
    for rows, speed_key, exponent, coeff_key, scaled_key, name, color, marker in (
        (tt, 'beta', 1, 'C_beta', 'I_over_delta', 'TT cut', ORANGE, 's'),
        (gs, 'pair_speed', 9, 'limit', 'scaled_integral', 'Slow Goldstone cross cut', BLUE, 'o'),
    ):
        rows = sorted((row for row in rows if float(row[speed_key]) == 2), key=lambda i: float(i['delta']))
        s = values(rows, 'delta')
        ratio = values(rows, scaled_key)/values(rows, coeff_key)
        check(len(rows) == 3 and np.all(ratio > 0) and abs(ratio[0]-1) < abs(ratio[-1]-1),
              f'Cut edge quadrature mismatch for {name}')
        ax.loglog(s, ratio*s**exponent, ls='none', marker=marker, ms=4.5, color=color, label=name)
        ax.loglog(s, s**exponent, ls='--' if exponent == 1 else ':', color=color)
        mid = s[1]
        if exponent == 1:
            ax.annotate('$s$', (mid, mid**exponent), xytext=(4, 8),
                        textcoords='offset points', color=color)
        else:
            ax.annotate(fr'$s^{exponent}$', (mid, mid**exponent), xytext=(-12, 20),
                        textcoords='offset points', ha='right', color=color)
    ax.set(xlabel=r'Positive fractional shell offset $s$', ylabel='Cut / leading coefficient')
    ax.legend(loc='center left', bbox_to_anchor=(.05, .56))
    save(fig, dest)


def spectral(dest):
    rows = csv_rows('spectral_weak_limit.csv')
    c, Z = 1.4, .7
    fig, (ax, bx) = plt.subplots(1, 2, figsize=DOUBLE, layout='constrained')
    for p, col, ls in ((.20, BLUE, '-'), (.10, ORANGE, '--')):
        w = p*p
        ax.stairs([Z/(2*w)], [-w,w], baseline=0, color=col, linestyle=ls, label=fr'$p={p:.2f}$')
    ax.set(xlabel=r'Scaled frequency offset $E/p-c$', ylabel='Continuum density', xlim=(-.052, .052), ylim=(0,42))
    ax.legend(loc='center right', handlelength=1.4)
    ax.text(.04,.95,r'Area $Z=0.7$', ha='left', va='top', transform=ax.transAxes, fontsize=8)
    panel(ax, '(a) No finite-$p$ atom near $c$')
    for z, color, marker, ls in zip((.5,1.,2.), COLORS, MARKERS, ('-', '--', ':'), strict=True):
        group = sorted((row for row in rows if float(row['z']) == z), key=lambda i: float(i['p']))
        p, limit, result, err = (values(group, k) for k in ('p', 'limit', 'scaled_euclidean', 'error'))
        check(np.allclose(limit,Z/(z*z+c*c),rtol=1e-13) and np.allclose(abs(result-limit),err,rtol=1e-11),
              'Toy Stieltjes data mismatch')
        check(np.all(err > 0) and np.all(np.diff(err) > 0), 'Toy Stieltjes error grid mismatch')
        bx.loglog(p, err, ls, color=color, marker=marker, ms=3, label=f'{z:g}')
    bx.legend(title='$z$', loc='upper left', bbox_to_anchor=(.01,.98), handlelength=1.3)
    bx.set(xlabel=r'Momentum $p$ (toy units)', ylabel='Absolute transform error')
    panel(bx, '(b) Same limiting transform as a pole')
    save(fig, dest)


FIGURES = {
    'v5_goldstone_matching.pdf': goldstone,
    'v5_nonlinear_crossover.pdf': nonlinear,
    'v5_finite_record.pdf': records,
    'v5_cut_thresholds.pdf': cut_edges,
    'v5_spectral_control.pdf': spectral,
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--outdir', type=Path, default=MANUSCRIPT_FIGURES)
    parser.add_argument('--manifest', type=Path, help='Optional JSON report, stored outside manuscript source')
    args = parser.parse_args()
    provenance = load('source_provenance.json')
    for name, record in provenance.items():
        if 'staged_sha256' in record:
            check(digest(DATA / name) == record['staged_sha256'], f'Unlocked figure input: {name}')
        else:
            check(digest(ROOT / record['source']) == record['sha256'], f'Unlocked source: {name}')
    baseline = load('baseline_sha256.json')
    for name, checksum in baseline.items():
        check(digest(MANUSCRIPT_FIGURES / name) == checksum, f'Baseline changed: {name}')
    check(set(FIGURES).isdisjoint(baseline), 'Output collides with preserved baseline')
    args.outdir.mkdir(parents=True, exist_ok=True)
    if args.manifest is not None:
        reserved = {(args.outdir / name).resolve() for name in FIGURES}
        reserved |= {(MANUSCRIPT_FIGURES / name).resolve() for name in baseline}
        check(args.manifest.suffix == '.json' and args.manifest.resolve() not in reserved,
              'Manifest must be a noncolliding .json file')
    with TemporaryDirectory(prefix='.v5-draw-', dir=args.outdir) as tmp:
        temp = Path(tmp)
        for name, draw in FIGURES.items():
            path = temp / name
            draw(path)
            check(path.stat().st_size > 4 and path.read_bytes()[:4] == b'%PDF', f'Bad PDF: {name}')
        pdfs = {name: digest(temp / name) for name in FIGURES}
        for name in FIGURES:
            (temp / name).replace(args.outdir / name)
            print(f'{name}  {pdfs[name]}')
    for name, checksum in baseline.items():
        check(digest(MANUSCRIPT_FIGURES / name) == checksum, f'Baseline changed: {name}')
    if args.manifest is not None:
        result = {'python': platform.python_version(), 'numpy': np.__version__, 'matplotlib': mpl.__version__,
                  'figure_inputs_checked': sorted(provenance), 'preserved_baseline_sha256': baseline,
                  'generated_figure_sha256': pdfs}
        args.manifest.parent.mkdir(parents=True, exist_ok=True)
        args.manifest.write_text(json.dumps(result, indent=2) + '\n', encoding='utf-8')


if __name__ == '__main__':
    main()
