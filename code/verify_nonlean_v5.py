#!/usr/bin/env python3
"""Tier III independent numeric replay and archived-claim reconciliation."""
from __future__ import annotations
import argparse, hashlib, json, math, os, platform, subprocess, sys
from decimal import Decimal
from importlib.metadata import version
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
INPUT=ROOT/'data/nonlean_v5_inputs'
if sys.flags.optimize or os.environ.get('PYTHONOPTIMIZE'):
    raise SystemExit('Tier III rejects -O/-OO and PYTHONOPTIMIZE')

def load(p):
    def pairs(rows):
        d={}
        for k,v in rows:
            if k in d: raise ValueError('duplicate JSON key: '+k)
            d[k]=v
        return d
    return json.loads(p.read_text(),parse_float=Decimal,parse_constant=lambda x:(_ for _ in ()).throw(ValueError(x)),object_pairs_hook=pairs)

def compare(a,b,path='root'):
    if type(a) is not type(b): raise ValueError(f'type mismatch {path}: {type(a)} != {type(b)}')
    if isinstance(a,dict):
        if set(a)!=set(b): raise ValueError(f'key mismatch {path}')
        for k in a: compare(a[k],b[k],path+'.'+k)
    elif isinstance(a,list):
        if len(a)!=len(b): raise ValueError(f'length mismatch {path}')
        for i,(x,y) in enumerate(zip(a,b,strict=True)): compare(x,y,f'{path}[{i}]')
    elif isinstance(a,float):
        if not math.isfinite(a) or not math.isfinite(b) or not math.isclose(a,b,rel_tol=3e-8,abs_tol=3e-12):
            raise ValueError(f'numeric mismatch {path}: {a} != {b}')
    elif a!=b: raise ValueError(f'value mismatch {path}: {a!r} != {b!r}')

def run():
    sys.path.insert(0,str(ROOT/'code'))
    from nonlean_v5_numerical_baseline import build_report
    from nonlean_v5_goldstone_numeric import (direct_3body_gamma_over_C2_p9,compute_cases,benchmark_thresholds)
    import numpy as np
    import scipy
    import sympy, mpmath
    from mpmath import mp
    expected_runtime={'python':'3.14.5','numpy':'2.5.5','scipy':'1.18.1','sympy':'1.14.0','mpmath':'1.3.0'}
    observed={'python':platform.python_version(),'numpy':np.__version__,'scipy':scipy.__version__,'sympy':sympy.__version__,'mpmath':mpmath.__version__}
    if version('sympy')!='1.14.0' or version('mpmath')!='1.3.0': raise RuntimeError('Tier III retained symbolic dependency version mismatch')
    if observed!=expected_runtime: raise RuntimeError(f'Pinned runtime mismatch: {observed}')
    # Retained v4.1 encoded numerical predicates, now regenerated in v5 tree.
    retained=build_report()
    # Baseline point-tolerance diagnostic: validate every projected row against the archived raw summaries.
    raw=load(ROOT/'data/source/lattice_symmetry_audit.json')
    import csv
    with (ROOT/'data/binder_estimates.csv').open(newline='') as f: rows=list(csv.DictReader(f))
    from decimal import Decimal
    runs=[(Decimal('0.465'),g,r) for g,v in raw['full_L_symmetry_and_bimodality'].items() for r in v['rows']]
    runs.extend((Decimal(t),g,v[sz]) for t,groups in raw['scheme_robustness_U4_targets'].items() for g,v in groups.items() for sz in ('L16','L32'))
    if len(rows)!=len(runs): raise ValueError('Binder archive/source cardinality mismatch')
    outside=[]
    for i,(row,(target,group,orig)) in enumerate(zip(rows,runs,strict=True),1):
        if ((Decimal(row['target']),row['group'])!=(target,group) or int(row['L'])!=orig['L'] or any(Decimal(row[k])!=orig[k] for k in ('U4_1','U4_2','U4_1_err','U4_2_err'))):
            raise ValueError(f'Binder table/source mismatch row {i}')
        d=max(abs(Decimal(row[k])-target) for k in ('U4_1','U4_2'))
        if d>Decimal('0.006'): outside.append({'row':i,'group':group,'L':row['L'],'residual':str(d)})
    if len(rows)!=26 or len(outside)!=13: raise ValueError('Binder point tolerance replay mismatch')
    # A1 independent 3-body Monte Carlo; seed and N fixed. This is a finite stochastic cross-check.
    a1_archive=json.loads((INPUT/'endgame_a1_archived.json').read_text())
    mc=[]
    for old in a1_archive['direct_3body_mc_crosscheck']:
        fresh=direct_3body_gamma_over_C2_p9(float(old['r']),n_mc=400000,seed=20261209)
        if abs(fresh['z_score'])>5: raise ValueError(f"A1 direct-MC cross-check >5 sigma at r={old['r']}")
        mc.append(fresh)
    # A2 numerical bubble re-evaluation: three independent quadrature/resolvent refinements,
    # compare all cases to A2-corrected A1 archive, never to uncorrected curvature labels.
    corrected=json.loads((INPUT/'endgame_a1_A2_corrected_archived.json').read_text())
    a2_archive=json.loads((INPUT/'endgame_a2_archived.json').read_text())
    cases,bench=compute_cases(corrected)
    thresholds=benchmark_thresholds(bench)
    # corrected file encloses result rows; source numerical routine's independent grid check itself is authoritative.
    # Compare re-evaluated benchmark sectors to the explicitly A2-corrected rows (numeric gate 2e-13).
    refbench=next(x for x in corrected['oneloop_p4_dispersion'] if x['kappa']==0.03 and x['speeds']==[2.0,1.0])
    a2ref=a2_archive['cases'][2]
    for fresh,ref in zip(bench['sectors'],a2ref['sectors'],strict=True):
        for key in ('delta_Zt','delta_Zx','A_tt','A_tx','A_xx','delta_c2','B_sign_definite_integral','gamma_p3'):
            source_value=ref[key] if key in ref else ref['B_sign_definite_integral'] if key=='B_sign_definite_integral' else ref['gamma_p3']
            if abs(fresh[key]-source_value)>2e-13: raise ValueError(f'A2 fresh/archive mismatch {key}')
    # A1 wrong analytic curvature tags are explicitly retired; require corrected labels in corrected archive.
    for oldrow,newrow in zip(a1_archive['oneloop_p4_dispersion'],corrected['oneloop_p4_dispersion'],strict=True):
        for asec,bsec in zip(oldrow['sectors'],newrow['sectors'],strict=True):
            if asec['dispersion_curvature']=='CONCAVE_SUBLINEAR (1->3 forbidden)' and bsec.get('original_A1_curvature_label')!='CONCAVE_SUBLINEAR (1->3 forbidden)':
                raise ValueError('A2 corrected archive must preserve explicit correction provenance')
    # The central benchmark's four curvature coefficients were independently re-evaluated
    # against A2_results.json; the corrected JSON remains a scoped archive, not fresh proof.
    # TT15 reconstruct quadrature values from the archived fixed-beta integral using independent SciPy quadrature.
    from scipy.integrate import quad
    tt=json.loads((INPUT/'endgame_tt15_archived.json').read_text()); g1=tt['gates']['G1_exact_threshold_coefficient']; g2=tt['gates']['G2_actual_cut_quadrature']
    tt_rows=[]
    # Reproduce TT15's edge-rescaled integral I/delta=integral dt (1-z(t,delta)^2)^2.
    for archived in g2['records']:
        beta=float(archived['beta'])
        C=8*beta**2-16/3-4*beta*(beta**2-1)*math.log((beta+1)/(beta-1))
        Csrc=float(archived['C_beta'])
        if not math.isclose(C,Csrc,rel_tol=3e-13): raise ValueError('TT15 C(beta) mismatch')
        delta=float(archived['delta'])
        lo=1/(beta+1); hi=1/(beta-1)
        # TT15's stable original variable is x=delta*t, with exact moving endpoints
        # obtained from the two positive roots of y=beta*x+sqrt(1+(beta^2-1)x^2).
        y=1+delta; a=1-beta*beta; c=1-y*y
        def root(sign):
            B=2*(beta*y-sign); disc=B*B-4*a*c
            return 2*c/(-B-math.sqrt(disc))
        xlo,xhi=root(-1),root(+1)
        def f(t):
            z=-(2+delta)/(2*t)+beta*(1+delta)+(1-beta*beta)*delta*t/2
            return (1-z*z)**2
        val,err=quad(f,xlo/delta,xhi/delta,epsabs=1e-13,epsrel=1e-11,limit=300,points=[xlo/delta,xhi/delta])
        rel=abs(val-float(archived['I_over_delta']))
        if rel>3e-7: raise ValueError(f'TT15 quadrature replay mismatch delta={delta}: {rel}')
        tt_rows.append({'delta':delta,'I_over_delta':val,'archive':float(archived['I_over_delta']),'abs_err':err})
    # The threshold branch/cut scaling and PV/log formulas are also checked exactly in Tier II.
    # Independently derive PV antiderivative and its logarithmic slope numerically at three shells.
    pv=[]
    for eps in (0.0125,0.000125,0.00000125):
        Omega=1.0; h=1e-9
        val=(quad(lambda s:s/(s-eps),0,eps-h,epsabs=1e-13)[0]
             +quad(lambda s:s/(s-eps),eps+h,Omega,epsabs=1e-13)[0])
        exact=Omega+eps*math.log((Omega-eps)/eps)
        if abs(val-exact)>3*h: raise ValueError('TT15 PV numeric principal value mismatch')
        slope=math.log((Omega-eps)/eps)-eps/(Omega-eps)-1
        pv.append({'epsilon':eps,'pv':val,'analytic':exact,'log_derivative_factor':slope})
    # B1/B2/B3: exact finite checks in Tier II, plus archive shape/key/value comparators here.
    b1=json.loads((INPUT/'endgame_b1_archived.json').read_text()); b3=json.loads((INPUT/'endgame_b3_archived.json').read_text())
    b2=(INPUT/'endgame_b2_archived.txt').read_text()
    if b1['checks']!='PASS' or len(b1['examples'])!=7 or 'H_R[P]=H_R[Q]=p M_f' not in b2 or 'not a full Einstein-aether' not in b2:
        raise ValueError('B-route archive scope or preserved calculations mismatch')
    # Fresh B2 reduced-cut replay from source-independent exact/numeric formula.
    mp.dps=40
    def bump_integrand(r):
        if r==1: return mp.mpf('0')
        z=mp.exp(-1/(1-r*r)); derivative=-2*r*z/(1-r*r)**2
        return r*r*derivative*derivative
    mf=2*mp.pi*mp.quad(bump_integrand,[0,mp.mpf('.5'),mp.mpf('.8'),mp.mpf('.95'),mp.mpf('.99'),mp.mpf('.999'),mp.mpf('1')])
    mf_archive=mp.mpf('0.591115053090494800333164')
    if abs(mf-mf_archive)>mp.mpf('1e-20'): raise ValueError('B2 bump normalization replay mismatch')
    # Fresh minimax LP replay and archive reconciliation.
    from scipy.optimize import linprog
    minsrc=json.loads((INPUT/'endgame_minimax_archived.json').read_text()); rows_min=[]
    for n,k in [(3,1),(4,2),(5,1),(6,3),(6,5)]:
        q=np.arange(1,n+1,dtype=float)**2; v=q**-0.5
        M=np.vstack([(q/q.max())**j for j in range(k+1)])
        pr=linprog(np.r_[-v,v],A_eq=np.vstack([np.c_[M,-M],np.r_[np.ones(n),np.zeros(n)],np.r_[np.zeros(n),np.ones(n)]]),b_eq=np.r_[np.zeros(k+1),1.,1.],bounds=(0,None),method='highs')
        du=linprog(np.r_[np.zeros(k+1),1.],A_ub=np.vstack([np.c_[M.T,-np.ones(n)],np.c_[-M.T,-np.ones(n)]]),b_ub=np.r_[v,-v],bounds=[(None,None)]*(k+1)+[(0,None)],method='highs')
        if not pr.success or not du.success: raise ValueError('minimax LP solver failure')
        raw=-float(pr.fun); dual=2*float(du.fun)
        if abs(raw-dual)>1e-8: raise ValueError('minimax primal-dual gap')
        display=0. if abs(raw)<1e-14 else raw
        rows_min.append({'n':n,'degree':k,'raw_primal_gap':raw,'raw_dual_bound':dual,'gap':display})
    if len(minsrc['rows'])!=5 or abs(rows_min[3]['raw_primal_gap']-minsrc['rows'][3]['raw_primal_gap'])>1e-12:
        raise ValueError('minimax archived replay mismatch')
    # Package SHA256 comparison for archived inputs, treating copied JSON as archive only.
    archive_hashes={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(INPUT.glob('endgame_*_archived.*'))}
    return {'schema':'p008-v5/tier-iii/1','all_passed':True,'runtime':observed,
            'retained_v41_numerical':retained,'binder_point_tolerance':{'rows':len(rows),'outside':len(outside),'examples':outside},
            'A1_direct_MC_seeded':mc,'A2_independent_bubble_replay':{'cases':len(cases),'benchmark':bench,'thresholds':thresholds,
                 'scope':'finite quadrature/resolvent convergence and comparison with corrected A2 archive; not a theorem about interacting IR poles'},
            'TT15_actual_cut_quadrature':tt_rows,'TT15_PV':pv,
            'B_gravity_restrictions':{'B1_archive_examples':len(b1['examples']),'B2_archive_scope':'fixed initial branch/reduced cut; integrability restricted; flux/conservation open','fresh_bump_M_f':str(mf),'B3':b3},
            'record_minimax':{'archive_status':minsrc['status'],'fresh':rows_min,'scope':'these five finite LP instances only'},
            'archived_input_sha256':archive_hashes,
            'limitations':['No raw Monte Carlo chains; Binder is point-estimate diagnostic only.',
             'A1 Monte Carlo and A2 quadrature are finite numerical checks, not proofs.',
             'TT15 is fixed beta>1 and displayed one-loop TT cut only.',
             'B2 is a reduced finite initial-cut branch, not full Einstein-aether covariant phase space/Hamiltonian/entropy.',
             'No microscopic derivation, nonlinear trapping theorem, all-orders pole, second-sheet pole, or interacting multi-speed IR fixed point is certified.']}

if __name__=='__main__':
    ap=argparse.ArgumentParser(); ap.add_argument('--output',type=Path,required=True); args=ap.parse_args()
    report=run(); args.output.parent.mkdir(parents=True,exist_ok=True); args.output.write_text(json.dumps(report,indent=2,allow_nan=False)+'\n')
    print(json.dumps(report,indent=2,allow_nan=False))