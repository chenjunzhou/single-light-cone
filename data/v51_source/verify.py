import numpy as np
import sympy as s
from scipy.integrate import quad
from scipy.optimize import brentq
from numpy.polynomial.legendre import leggauss
from fractions import Fraction
import json
from pathlib import Path
OUT=Path(__file__).parent

def bary(q):
    w=[s.prod(s.Rational(1,x-y) for y in q if y!=x) for x in q]
    return s.Matrix(w)/sum(x for x in w if x>0)

# 1. Improved-record exact controls. In each column: normalization, xi, xi*q.
q=s.Matrix([1,4,9]); v=s.Matrix([1,s.Rational(1,2),s.Rational(1,3)])
w=s.Matrix([s.Rational(5,8),-1,s.Rational(3,8)])
xi=s.ones(3,1)/6
mat=lambda xi:s.Matrix.vstack(s.ones(1,3),xi.T,s.matrix_multiply_elementwise(xi,q).T)
assert mat(xi)*w==s.zeros(3,1)
assert (v.T*w)[0]==s.Rational(1,4)
xi2=v/6
assert (mat(xi2)*w)[1]==s.Rational(1,24)
assert mat(xi2).rank()==3
# finite jet degree moments and improvement row spans
for m in range(9):
    K=m//2+1
    nodes=[i*i for i in range(1,K+3)]; ww=bary(nodes)
    assert all(sum(ww[i]*nodes[i]**j for i in range(len(nodes)))==0 for j in range(K+1))
    assert sum(ww[i]/s.sqrt(nodes[i]) for i in range(len(nodes)))!=0
print('IMPROVEMENT exact: matched common xi, gap 1/4; adaptive xi record gap 1/24; m=0..8 moment checks PASS')

# 2. Symmetric radial resolvent exact cofactor check, no Taylor truncation.
t=s.symbols('t'); rows=[]
for N in range(2,8):
    nodes=list(range(1,N+1)); nodes=[i*i for i in nodes]; ww=bary(nodes)
    for b in [s.Rational(1,3),-s.Rational(1,N+1),s.Rational(0)]:
        a=s.Rational(2); S=s.diag(*nodes); H=a*s.eye(N)+b*s.ones(N)
        ds=[a+t*z for z in nodes]
        cof=[]
        for i in range(N):
            inds=[j for j in range(N) if j!=i]
            ci=s.prod(ds[j] for j in inds)+b*sum(s.prod(ds[j] for j in inds if j!=k) for k in inds)
            cof.append(s.expand(ci))
        M=sum(ww[i]*nodes[i]**(N-1) for i in range(N))
        num=s.expand(sum(ww[i]*cof[i] for i in range(N)))
        assert s.expand(num-(-1)**(N-1)*M*t**(N-1))==0
        # rows of cofactor polynomial coefficient basis invertible; evaluate directly at rational t=1/7
        A=s.Matrix([[cof[i].coeff(t,j) for i in range(N)] for j in range(N)])
        assert A.det()!=0
        tp=s.Rational(1,7); G=(H+tp*S).inv()
        lhs=sum(ww[i]*G[i,i] for i in range(N)); rhs=num.subs(t,tp)/(H+tp*S).det()
        assert lhs==rhs
        assert s.sign(lhs)==(-1)**(N-1)
        rows.append(dict(N=N,b=str(b),rank=A.rank(),M=str(M),test_ratio=str(lhs)))
print('RADIAL exact: 18 cofactor, rank and direct matrix inverse checks PASS')
# Fourier-space energy with g=r^2 exp(-r^2), spatial Fourier convention d^3k/(2pi)^3.
energies=[]
for N in [3,4,6]:
    nodes=np.arange(1,N+1,dtype=float)**2; ww=bary([int(x) for x in nodes]); M=float(sum(ww[i]*int(nodes[i])**(N-1) for i in range(N)))
    H=2*np.eye(N)+.3*np.ones((N,N)); S=np.diag(nodes)
    for L in [0.5,1.,2.,5.]:
        def fun(k):
            t=(k/L)**2
            ghat2=np.pi**3*(1.5-k*k/4)**2*np.exp(-k*k/2)
            det=np.linalg.det(H+t*S)
            num=(-1)**(N-1)*M*t**(N-1)
            return -.5*L**(-1)*k*k/(2*np.pi**2)*ghat2*num/det
        E,err=quad(fun,0,15,epsabs=1e-15,epsrel=1e-10)
        assert np.sign(E)==(-1)**N
        energies.append(dict(N=N,L=L,deltaE_A4=E,quaderr=err))
print('RADIAL integrated sign: 12 independent scale integrals PASS')

# 3. Slow threshold, fixed p and r, with exact E_s(k)=k-gamma*k^3 in the local interval.
# The matched vertex in this test is intentionally ONLY the original CQ_sQ_f;
# this is not an assertion about the actual one-loop matched vertex.
x,wg=leggauss(80); z=x; t01=(x+1)/2; wt=wg/2
p=.5; r=2.; C=1.

def threshold(eps,gamma):
    Ep=p-gamma*p**3; vh=1-3*gamma*p*p; D=Ep**2-p*p
    acc=0.
    for zz, wz in zip(z,wg):
        def kdiff(y):
            Q=eps*y
            k=np.sqrt(p*p+Q*Q-2*p*Q*zz)
            dk=(Q*Q-2*p*Q*zz)/(k+p)
            dE=dk*(1-gamma*(p*p+p*k+k*k))
            return Q,k,dE
        def edge(y):
            Q,k,dE=kdiff(y); return 1-dE/eps-r*y
        ymax=brentq(edge,0,2/(r-abs(vh)),xtol=1e-13)
        y=ymax*t01; Q,k,dE=kdiff(y); E=Ep+dE
        Om=eps-dE; inv=(Om-r*Q)*(Om+r*Q)
        B=D+eps*E+Ep*dE+p*Q*zz
        acc+=wz*ymax*np.sum(wt*y*y*B*B*inv*inv/E)
    val=C*C/(64*np.pi**3*r**3)*eps**3*acc
    coeff=C*C*r*r/(420*np.pi**3*Ep*(r*r-vh*vh)**4)
    pred=coeff*(D*D*eps**7 if gamma else p*p*eps**9)
    return val,pred
cuts=[]
for gam in [0.,.05]:
    for e in [1e-3,1e-4,1e-5,1e-6,1e-7]:
        val,pred=threshold(e,gam)
        cuts.append(dict(gamma=gam,eps=e,cut=val,asymptotic=pred,ratio=val/pred))
    assert abs(cuts[-1]['ratio']-1)<5e-5
print('CUT curved/linear edge: 10 direct angular integrations PASS')
# Check closed angular coefficient vs independent numerical double integral, arbitrary subthreshold vh.
for vh in [0.,.4,1.,1.5]:
    val=0.
    for zz,wz in zip(z,wg):
        ymax=1/(r-vh*zz); y=ymax*t01
        val+=wz*ymax*np.sum(wt*y*y*((1+vh*y*zz)**2-r*r*y*y)**2)
    pred=16*r**5/(105*(r*r-vh*vh)**4)
    assert abs(val/pred-1)<1e-11
print('CUT coefficient: 4 direct integrations PASS')
(OUT/'results.json').write_text(json.dumps(dict(radial_exact=rows,radial_energy=energies,threshold=cuts),indent=2)+'\n')
for x in cuts: print(x)
