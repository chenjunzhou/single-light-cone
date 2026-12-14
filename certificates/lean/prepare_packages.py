#!/usr/bin/env python3
"""Populate an external Lean package mirror from the bundled Lake lockfile."""
import argparse
import json
import os
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True, help='new mirror directory outside the archive')
    args = parser.parse_args()
    output = args.output.expanduser().resolve()
    if output.is_relative_to(ROOT) or output.exists():
        parser.error('--output must be a new directory outside the archive')
    manifest = json.loads((HERE / 'lake-manifest.json').read_text(encoding='utf-8'))
    pins = manifest['packages']
    output.mkdir(parents=True, exist_ok=False)
    env = dict(os.environ, GIT_TERMINAL_PROMPT='0')
    for pin in pins:
        name, url, rev = pin['name'], pin['url'], pin['rev']
        path = output / name
        path.mkdir()
        git = ['git', '-C', str(path)]
        for args in (['init', '--quiet'], ['remote', 'add', 'origin', url],
                     ['fetch', '--quiet', '--depth=1', 'origin', rev],
                     ['checkout', '--quiet', '--detach', rev]):
            subprocess.run(git + args, env=env, check=True)
        head = subprocess.check_output(git + ['rev-parse', 'HEAD'], env=env, text=True).strip()
        if head != rev:
            raise RuntimeError(f'{name}: checked out {head}, expected {rev}')
        print(f'{name} {head}', flush=True)
    print(f'Prepared {len(pins)} pinned checkouts.', flush=True)


if __name__ == '__main__':
    main()
