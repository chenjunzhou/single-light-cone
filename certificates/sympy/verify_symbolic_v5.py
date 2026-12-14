#!/usr/bin/env python3
"""Tier II: retained v4.1 exact audit plus exact zero-float Endgame identities."""
import ast
import hashlib
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
if sys.flags.optimize or __import__('os').environ.get('PYTHONOPTIMIZE'):
    raise SystemExit('Tier II requires non-optimized Python; -O/-OO and PYTHONOPTIMIZE are forbidden')
sys.path.insert(0, str(HERE))
from nonlean_v5_exact_baseline import verify_tier2_symbolic
from nonlean_v5_goldstone_exact import symbolic_checks, verify_goldstone_ward_identity_symbolic
from nonlean_v5_exact_endgame import finite_record, goldstone_tree, gravity, tt15


def verify():
    sources = ('verify_symbolic_v5.py','nonlean_v5_exact_endgame.py','nonlean_v5_goldstone_exact.py',
               'nonlean_v5_exact_baseline.py','verify_symbolic_v41.py')
    hashes = {}
    for name in sources:
        raw=(HERE/name).read_bytes()
        hashes[name]=hashlib.sha256(raw).hexdigest()
        for node in ast.walk(ast.parse(raw)):
            if ((isinstance(node,ast.Constant) and isinstance(node.value,(float,complex)))
                or isinstance(node,ast.IfExp) and isinstance(node.test,ast.Constant) and isinstance(node.test.value,bool)):
                if isinstance(node,ast.Constant) and isinstance(node.value,(float,complex)):
                    raise RuntimeError(f'floating literal in exact file {name}:{node.lineno}')
            if isinstance(node,ast.Call) and ((isinstance(node.func,ast.Name) and node.func.id in {'float','complex','evalf'}) or
                (isinstance(node.func,ast.Attribute) and node.func.attr in {'Float','evalf','nfloat'})):
                raise RuntimeError(f'inexact operation in exact file {name}:{node.lineno}')
    return {'schema':'p008-v5/tier-ii/1','all_passed':True,
            'scope':'Encoded exact identities and finite examples only; no whole-manuscript physical proof.',
            'source_sha256':hashes,'inherited_v41':verify_tier2_symbolic(),
            'A1_zero_momentum_Ward':verify_goldstone_ward_identity_symbolic(),
            'A2_exact_Feynman_projection_IBP':symbolic_checks(),
            'Goldstone_tree_and_independent_matching':goldstone_tree(),
            'TT15_fixed_beta_threshold_PV':tt15(),
            'finite_record_B1_B2':finite_record(),
            'restricted_B1_B2_B3':gravity()}


if __name__=='__main__':
    report=verify()
    def guard(v):
        if isinstance(v,(float,complex)): raise RuntimeError('non-exact numeric in Tier II report')
        if isinstance(v,dict):
            for x in v.values(): guard(x)
        elif isinstance(v,(list,tuple)):
            for x in v: guard(x)
    guard(report)
    print(json.dumps(report,indent=2,allow_nan=False))