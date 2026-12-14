#!/usr/bin/env python3
"""Verify the closed archive inventory and freshly replay Tiers I, II and III."""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
import platform
import re
import stat
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
MANIFEST = 'SHA256SUMS.txt'
RUNTIME = '3.14.5'


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify_inventory():
    manifest = ROOT / MANIFEST
    check(stat.S_ISREG(manifest.lstat().st_mode), 'checksum manifest is not a regular file')
    expected = {}
    for line in manifest.read_text(encoding='utf-8').splitlines():
        match = re.fullmatch(r'([a-f0-9]{64})  ([A-Za-z0-9_./-]+)', line)
        check(match is not None, 'malformed checksum row')
        digest, name = match.groups()
        check(name != MANIFEST and name not in expected and
              all(part and not part.startswith('.') for part in name.split('/')),
              f'unsafe or duplicate checksum path: {name}')
        expected[name] = digest
    actual = {}
    for directory, dirs, files in os.walk(ROOT):
        for name in dirs + files:
            path = Path(directory) / name
            mode = path.lstat().st_mode
            rel = path.relative_to(ROOT).as_posix()
            if name in dirs:
                check(stat.S_ISDIR(mode), f'unexpected directory entry type: {rel}')
            else:
                check(stat.S_ISREG(mode), f'unexpected file entry type: {rel}')
                if rel != MANIFEST:
                    actual[rel] = path
    check(actual.keys() == expected.keys(), 'inventory mismatch: missing=' +
          repr(sorted(expected.keys() - actual.keys())) + '; extra=' +
          repr(sorted(actual.keys() - expected.keys())))
    for rel, path in sorted(actual.items()):
        check(sha(path) == expected[rel], f'sha256 mismatch: {rel}')
    return len(expected)


def load(path):
    def pairs(rows):
        result = dict(rows)
        check(len(result) == len(rows), f'duplicate JSON key in {path.name}')
        return result

    def reject_constant(value):
        raise ValueError(f'nonfinite JSON value in {path.name}: {value}')

    return json.loads(path.read_text(encoding='utf-8'), object_pairs_hook=pairs,
                      parse_constant=reject_constant)


def compare(actual, expected, where, *, numeric=False):
    check(type(actual) is type(expected), f'type mismatch: {where}')
    if isinstance(actual, dict):
        check(actual.keys() == expected.keys(), f'key mismatch: {where}')
        for name in actual:
            compare(actual[name], expected[name], f'{where}.{name}', numeric=numeric)
    elif isinstance(actual, list):
        check(len(actual) == len(expected), f'length mismatch: {where}')
        for index, (a, b) in enumerate(zip(actual, expected, strict=True)):
            compare(a, b, f'{where}[{index}]', numeric=numeric)
    elif where in ('Tier III.retained_v41_numerical.runtime.system', 'Tier III.retained_v41_numerical.runtime.machine'):
        # These identify the host, not a scientific result. Preserve them in the raw report.
        check(isinstance(actual, str) and bool(actual.strip()), f'missing host metadata: {where}')
    elif numeric and isinstance(actual, float):
        check(math.isfinite(actual) and math.isfinite(expected) and
              math.isclose(actual, expected, rel_tol=3e-8, abs_tol=3e-12),
              f'numerical reference mismatch: {where}: {actual!r} != {expected!r}')
    else:
        check(actual == expected, f'value mismatch: {where}: {actual!r} != {expected!r}')


def run_script(script, args, log, env):
    with log.open('xb') as handle:
        result = subprocess.run([sys.executable, '-I', '-B', str(ROOT / script), *args],
                                cwd=log.parent, env=env, stdin=subprocess.DEVNULL,
                                stdout=handle, stderr=subprocess.STDOUT)
    check(result.returncode == 0, f'{script} failed ({result.returncode}); see {log.name}')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--inventory-only', action='store_true', help='verify manifest without scientific replay')
    parser.add_argument('--lean-packages', type=Path, help='outside directory with nine locked Git checkouts')
    parser.add_argument('--output-dir', type=Path, help='new results directory outside the archive tree')
    parser.add_argument('--from-source', action='store_true', help='disable the Mathlib binary cache')
    args = parser.parse_args()
    check(not sys.flags.optimize and not os.environ.get('PYTHONOPTIMIZE'), 'use ordinary Python; no -O/-OO')
    count = verify_inventory()
    print(f'Inventory: PASS ({count} checksummed payload files; manifest excluded from its own list)', flush=True)
    if args.inventory_only:
        return
    if args.lean_packages is None or args.output_dir is None:
        parser.error('full replay requires --lean-packages and --output-dir')
    packages = args.lean_packages.expanduser().resolve()
    out = args.output_dir.expanduser().resolve()
    check(not out.is_relative_to(ROOT) and not packages.is_relative_to(ROOT),
          'results and Lean dependency mirror must be outside the archive tree')
    check(packages.is_dir(), 'missing Lean package mirror; see certificates/lean/README.md')
    check(platform.python_version() == RUNTIME, f'full replay requires Python {RUNTIME}')
    out.mkdir(parents=True, exist_ok=False)
    env = os.environ.copy()
    for name in ('PYTHONPATH', 'PYTHONHOME', 'LEAN_PATH', 'LEAN_SRC_PATH', 'LAKE_HOME'):
        env.pop(name, None)
    env.update(PYTHONDONTWRITEBYTECODE='1', PYTHONNOUSERSITE='1', TZ='UTC',
               OPENBLAS_NUM_THREADS='1', OMP_NUM_THREADS='1', MKL_NUM_THREADS='1',
               VECLIB_MAXIMUM_THREADS='1')

    lean_dir = out / 'tier_i'
    lean = ['--packages-dir', str(packages), '--logs', str(lean_dir)]
    if args.from_source:
        lean.append('--from-source')
    run_script('certificates/lean/verify_lean_v5.py', lean, out / 'tier_i.log', env)
    first = load(lean_dir / 'lean_v5_audit.json')
    first_ref = load(ROOT / 'data/tier_i_lean_reference.json')
    check(first['status'] == 'PASS_SCOPED_TIER_I_KERNEL', 'Lean audit status is not PASS')
    # Publish only portable fields; leave the authoritative raw audit and logs intact.
    lean_reference_keys = ('status', 'toolchain', 'expected_lean_commit', 'modules',
                           'allowed_axioms', 'dependencies', 'source_sha256', 'runner_sha256', 'audit')
    for key in lean_reference_keys:
        if key == 'dependencies':
            # The pin runner accepts the same origin with or without a .git suffix.
            def canonical(rows):
                return [dict(row, origin=row['origin'].removesuffix('.git')) for row in rows]
            compare(canonical(first[key]), canonical(first_ref[key]), f'Tier I.{key}')
        else:
            compare(first[key], first_ref[key], f'Tier I.{key}')
    portable = {key: first[key] for key in (*lean_reference_keys, 'scope')}
    portable['dependency_mode'] = first['mathlib_cache']['mode']
    portable['raw_report_sha256'] = sha(lean_dir / 'lean_v5_audit.json')
    (out / 'tier_i_portable.json').write_text(json.dumps(portable, ensure_ascii=False, indent=2) + '\n',
                                             encoding='utf-8')
    print(f"Tier I: {first['status']} ({first['audit']['direct_declarations']} declarations)", flush=True)

    second_path = out / 'tier_ii_exact.json'
    run_script('certificates/sympy/verify_symbolic_v5.py', [], second_path, env)
    second = load(second_path)
    check(second['all_passed'] is True, 'exact report status is not PASS')
    compare(second, load(ROOT / 'data/tier_ii_exact_reference.json'), 'Tier II')
    print('Tier II: PASS_SCOPED_EXACT (exact reference match)', flush=True)

    third_path = out / 'tier_iii_numeric.json'
    run_script('code/verify_nonlean_v5.py', ['--output', str(third_path)], out / 'tier_iii.log', env)
    third = load(third_path)
    third_ref = load(ROOT / 'data/tier_iii_numeric_reference.json')
    check(third['all_passed'] is True, 'numeric report status is not PASS')
    # Reference file is frozen. Independently check its original digests against provenance,
    # and the replay's digests against the actual, possibly path-redacted payload copies.
    provenance = load(ROOT / 'data/input_provenance.json')
    compare(third_ref['archived_input_sha256'], {n: v['original_sha256'] for n, v in provenance.items()}, 'Tier III.original_digests')
    compare(third['archived_input_sha256'], {n: v['distributed_sha256'] for n, v in provenance.items()}, 'Tier III.distributed_digests')
    compare({k: v for k, v in third.items() if k != 'archived_input_sha256'},
            {k: v for k, v in third_ref.items() if k != 'archived_input_sha256'}, 'Tier III', numeric=True)
    print('Tier III: PASS_SCOPED_NUMERIC (reference match within tolerance)', flush=True)

    delta = out / 'v51_checks.json'
    run_script('certificates/v51/verify_v51.py', [], delta, env)
    checks51 = load(delta)
    check(isinstance(checks51, dict) and bool(checks51), 'missing v5.1 evidence')
    print('v5.1: scoped verifier completed', flush=True)

    trilemma = out / 'trilemma_checks.json'
    run_script('certificates/sympy/verify_trilemma.py', [], trilemma, env)
    checks_trilemma = load(trilemma)
    check(isinstance(checks_trilemma, dict) and checks_trilemma.get('status') == 'PASS', 'trilemma verifier failed')
    print('Conditional response: PASS (exact symbolic + rational certificate)', flush=True)

    check(verify_inventory() == count, 'inventory changed during replay')
    summary = {
        'status': 'PASS_SCOPED_V53', 'v51_report': delta.name, 'trilemma_report': trilemma.name, 'host_metadata': third['retained_v41_numerical']['runtime'], 'payload_files_verified': count,
        'inventory_rechecked': True, 'manuscript_pdf_sha256': sha(ROOT / 'manuscript/main.pdf'),
        'tier_i': {'status': first['status'], 'report': 'tier_i/lean_v5_audit.json',
                   'dependency_mode': first['mathlib_cache']['mode'], **first['audit']['counts'],
                   'sorry': first['audit']['sorry_occurrences'], 'custom_axioms': first['audit']['custom_axiom_declarations']},
        'tier_ii': {'status': 'PASS_SCOPED_EXACT', 'report': second_path.name,
                    'byte_identical_to_reference': sha(second_path) == sha(ROOT / 'data/tier_ii_exact_reference.json'),
                    'retained_groups': len(second['inherited_v41']['checks'])},
        'tier_iii': {'status': 'PASS_SCOPED_NUMERIC', 'report': third_path.name,
                     'retained_predicates': third['retained_v41_numerical']['checks_executed'],
                     'binder_rows': third['binder_point_tolerance']['rows'],
                     'binder_rows_outside_point_tolerance': third['binder_point_tolerance']['outside'],
                     'archived_inputs': len(provenance)},
    }
    (out / 'summary.json').write_text(json.dumps(summary, indent=2) + '\n', encoding='utf-8')
    with (out / 'RESULT_SHA256SUMS.txt').open('x', encoding='utf-8') as handle:
        for path in sorted(out.rglob('*')):
            if path.is_file() and path.name != 'RESULT_SHA256SUMS.txt':
                handle.write(f'{sha(path)}  {path.relative_to(out).as_posix()}\n')
    print(summary['status'], flush=True)


if __name__ == '__main__':
    try:
        main()
    except (OSError, ValueError, RuntimeError, KeyError) as error:
        sys.exit(f'FAIL: {error}')
