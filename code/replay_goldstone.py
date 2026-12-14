# v5 Section III package: rates, records, cuts, and baseline figure tests
# Replay the fast-to-slow rate coefficient against the angular reduction, exact
# finite-record moments, TT threshold edge, and Goldstone off-shell edge samples.
# No microscopic gravity, full Goldstone pole, or TT unitarity result is implied.
from __future__ import annotations

import argparse
import csv
import json
import math
from fractions import Fraction
from pathlib import Path

import numpy as np
from scipy.integrate import quad

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / 'data' / 'figures'


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def rate(r):
    split = (r - 1) / (r + 1)
    def primitive(d, A): return A * A * d**3 / 3 - A * d**4 / 2 + d**5 / 5
    def f(x):
        A = (r * r - 1) * (1 - x)**2
        return primitive(4 * x, A) if 4 * x < A else primitive(A, A)
    numeric = quad(f, 0, 1, points=[split], epsabs=1e-18, epsrel=2e-12)[0] / 2
    exact = 4 * (r - 1)**5 * (11 * r**5 + 121 * r**4 + 462 * r**3 + 242 * r**2 + 55 * r + 5) / (1155 * (r + 1)**6)
    return numeric, exact


def moments():
    result = []
    saved_rows = list(csv.DictReader((DATA / 'finite_record_examples.csv').open(newline='', encoding='utf-8')))
    for m in range(9):
        degree = 0 if m == 0 else m // 2 + 1
        n = degree + 2
        nodes = [i * i for i in range(1, n + 1)]
        weights = [Fraction(1, math.prod(x - y for y in nodes if y != x)) for x in nodes]
        pos = sum(max(w, 0) for w in weights)
        neg = -sum(min(w, 0) for w in weights)
        require(pos == neg, f'barycentric mass mismatch at m={m}')
        for j in range(degree + 1):
            require(sum(w * x**j for w, x in zip(weights, nodes)) == 0, f'moment failure m={m}, j={j}')
        plus = sum((max(w, 0) / pos) / Fraction(math.isqrt(x)) for w, x in zip(weights, nodes))
        minus = sum((-min(w, 0) / neg) / Fraction(math.isqrt(x)) for w, x in zip(weights, nodes))
        gap = float(abs(plus - minus))
        saved = saved_rows[m]
        require(abs(float(saved['gap']) - gap) < 2e-12, f'saved gap mismatch at m={m}')
        result.append({'jet_order': m, 'degree_bound': degree, 'sectors': n, 'gap': gap})
    return result


def main():
    parser = argparse.ArgumentParser(description='Read-only replay of figure data diagnostics (stdout by default).')
    parser.add_argument('--output', type=Path, default=None, help='Optional external JSON output path (must lie outside archive root).')
    args = parser.parse_args()
    if args.output is not None:
        resolved_out = args.output.resolve()
        require(ROOT not in resolved_out.parents and resolved_out != ROOT, 'Refusing to write inside frozen archive root')

    rates = list(csv.DictReader((DATA / 'goldstone_rate.csv').open(newline='', encoding='utf-8')))
    rate_errors = []
    for row in rates:
        r = float(row['speed_ratio'])
        direct, closed = rate(r)
        require(math.isclose(direct, float(row['K_angle']), rel_tol=2e-12), f'K_angle mismatch at r={r}')
        require(math.isclose(closed, float(row['K_exact']), rel_tol=2e-12), f'K_exact mismatch at r={r}')
        rate_errors.append(abs(direct - closed) / closed)
    tt = list(csv.DictReader((DATA / 'tt_cut.csv').open(newline='', encoding='utf-8')))
    tt_errors = [float(x['relative_error']) for x in tt if float(x['delta']) == 1e-6]
    require(len(tt_errors) == 4 and max(tt_errors) < 1e-5, 'TT cut diagnostic check failed')
    slow = list(csv.DictReader((DATA / 'goldstone_slow_cut.csv').open(newline='', encoding='utf-8')))
    for rr in (1.25, 1.5, 2., 3.):
        trip = sorted((x for x in slow if float(x['pair_speed']) == rr), key=lambda x: float(x['delta']), reverse=True)
        require(len(trip) == 3 and float(trip[-1]['rel_error']) < float(trip[0]['rel_error']), f'slow cut diagnostic failed at r={rr}')
    gap_data = moments()
    result = {
        'rate_points': len(rates),
        'max_relative_rate_error': max(rate_errors),
        'exact_record_orders': len(gap_data),
        'record_moment_identity': 'PASS',
        'TT_beta_samples': len(tt),
        'TT_max_relative_error_at_1e-6': max(tt_errors),
        'Goldstone_offshell_cut_samples': len(slow),
        'rate_scope': 'leading fast->fast+slow+slow tree contact cut',
        'record_scope': 'finite polynomial moment examples; not by themselves continuum minimax theorem',
        'threshold_scope': 'selected off-shell/linear cut quadratures only',
    }
    payload = json.dumps(result, indent=2) + '\n'
    if args.output is not None:
        args.output.write_text(payload, encoding='utf-8')
    print(payload, end='')


if __name__ == '__main__':
    main()
