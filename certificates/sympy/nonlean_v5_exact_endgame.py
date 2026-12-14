"""Exact checks of selected Endgame1 identities, with no numerical quadrature."""
import sympy as s


def tt15():
    # beta=1+b fixes the domain in the logarithms, without force-expanding them.
    b, u, x, eta, t, z, d, L = s.symbols('b u x eta t z d L', positive=True)
    beta = 1+b
    z_of_x = (1+x**2-(1+eta-beta*x)**2)/(2*x)
    lo, hi = 1/(beta+1), 1/(beta-1)
    assert s.cancel(z_of_x.subs(x, eta*lo)+1) == 0
    assert s.cancel(z_of_x.subs(x, eta*hi)-1) == 0
    assert s.cancel(s.limit(z_of_x.subs(x, eta*t), eta, 0)-(beta-1/t)) == 0
    # Use positivity of b and b+2 at the integration endpoints.
    quotient, remainder = s.div((1-(beta-u)**2)**2, u**2, u)
    primitive = s.integrate(quotient+remainder/u**2, u)
    value = primitive.subs(u, b+2)-primitive.subs(u, b)
    ref = 8*beta**2-s.Rational(16,3)-4*beta*(beta**2-1)*s.log((beta+1)/(beta-1))
    assert s.simplify(s.expand_log(value-ref)) == 0
    transformed = (1-(beta-1/t)**2)**2
    assert s.cancel(transformed.subs(t, 1/(beta-z))*s.diff(1/(beta-z),z)
                    -(1-z*z)**2/(beta-z)**2) == 0
    # Evaluate the two PV pieces with a symmetric exclusion d around epsilon.
    eps, h, left, right = s.symbols('epsilon h left right', positive=True)
    # Demonstrate the primitives on both sides and carry independent endpoint lengths.
    for P in (x+eps*s.log(x-eps), x+eps*s.log(eps-x)):
        assert s.cancel(P.diff(x)-x/(x-eps)) == 0
    plus = lambda y,value: y+eps*s.log(value)
    excluded = plus(eps-h,h)-plus(0,left)+plus(L,right)-plus(eps+h,h)
    pv_truncated = excluded.subs({left:eps,right:L-eps})
    regular = L+eps*(s.log(L-eps)-s.log(eps))
    assert s.simplify(s.limit(pv_truncated,h,0)-regular) == 0
    assert s.simplify(s.diff(regular,eps) - (s.log(L-eps)-s.log(eps)-eps/(L-eps)-1)) == 0
    return {'branch': 'fixed beta>1, 0<s<beta-1', 'C_beta': str(ref.subs(b,s.Symbol('beta')-1)),
            'PV_above_shell': str(regular), 'slope': 'Re edge slope contains -(A/pi) log(Omega/|epsilon|)'}


def goldstone_tree():
    l1,l2,k,v1,v2,r,x,y = s.symbols('lambda1 lambda2 kappa v1 v2 r x y', positive=True)
    H = 2*s.Matrix([[l1*v1**2,k*v1*v2],[k*v1*v2,l2*v2**2]])
    assert s.factor(H.det()) == -4*v1**2*v2**2*(k**2-l1*l2)
    Q = s.Matrix(s.symbols('Q1 Q2'))
    h = s.Matrix(s.symbols('h1 h2'))
    L = (h.T*Q)[0] - (h.T*H*h)[0]/2
    reduced = s.expand(L.subs(dict(zip(h,H.inv()*Q))))
    assert s.cancel(reduced-(Q.T*H.inv()*Q)[0]/2) == 0
    C = s.factor(H.inv()[0,1]/(v1*v2))
    assert s.cancel(C+k/(2*(l1*l2-k*k)*v1**2*v2**2)) == 0
    a, xc = (r*r-1)*(1-x)**2, (r-1)/(r+1)
    integrand = s.expand(y*y*(a-y)**2)
    low = s.integrate(integrand,(y,0,4*x))
    high = s.integrate(integrand,(y,0,a))
    K = s.factor((s.integrate(low,(x,0,xc))+s.integrate(s.expand(high),(x,xc,1)))/2)
    target = 4*(r-1)**5*(11*r**5+121*r**4+462*r**3+242*r**2+55*r+5)/(1155*(r+1)**6)
    assert s.cancel(K-target) == 0 and s.limit(K/(r-1)**5,r,1) == s.Rational(8,165)
    p0sq, psq, sa, d = s.symbols('p0sq psq S_a d',real=True)
    att,atx,axx = s.symbols('A_tt A_tx A_xx')
    kernel = att*p0sq**2+atx*p0sq*psq+(axx+d)*psq**2
    projection = s.expand(kernel.subs(p0sq,-sa*psq)).coeff(psq,2)
    assert projection == att*sa**2-atx*sa+axx+d
    return {'C': str(C), 'K': str(K), 'near_equal_K_over_r_minus_1_to_5':'8/165',
            'quartic_kernel_on_tree_shell_with_independent_d': str(projection)}


def normalized_difference(q_values):
    w = [1/s.prod(a-b for b in q_values if b != a) for a in q_values]
    return s.Matrix(w)/sum(x for x in w if x > 0)


def gravity():
    q,N,Ft,k,g,p,M,R,G = s.symbols('q N Ft k g p M R G', positive=True)
    v = s.Matrix(s.symbols('v0:3',real=True))
    shift = s.Matrix(s.symbols('N0:3',real=True))
    flat = dict.fromkeys(shift,0) | {N: 1}
    lag = (Ft-shift.dot(v))**2/(2*N*q) - N*v.dot(v)/2
    rho = -lag.diff(N).subs(flat)
    j = -s.Matrix([lag.diff(n).subs(flat) for n in shift])
    T00 = (1-1/(2*q))*Ft**2+v.dot(v)/2
    J0 = -(1-1/q)*Ft**2
    assert s.cancel(rho-T00-J0) == 0
    assert j == v*Ft/q and (j-Ft*v+(1-1/q)*Ft*v).applyfunc(s.cancel) == s.zeros(3,1)
    assert rho.subs(Ft,0) == v.dot(v)/2 and j.subs(Ft,0) == s.zeros(3,1)
    xyz = s.symbols('x y z',real=True)
    lap = lambda f: sum(s.diff(f,a,2) for a in xyz)
    grad = lambda f: s.Matrix([s.diff(f,a) for a in xyz])
    psi = s.Function('psi')(*xyz)
    metric = 2*psi*s.eye(3)
    divergence = s.Matrix([sum(s.diff(metric[i,m],xyz[m]) for m in range(3)) for i in range(3)])
    flux = divergence-grad(s.trace(metric))
    Rlin = sum(s.diff(flux[i],xyz[i]) for i in range(3))
    assert s.expand(Rlin+4*lap(psi)) == 0 and flux == -4*grad(psi)
    # Outward flux of the linear ADM integrand on the specified bare cut.
    Ecut = s.cancel(-R**2/G*s.diff(G*p*M/R,R))
    assert Ecut == p*M and s.diff(s.diff(Ecut,p),M) == s.diff(s.diff(Ecut,M),p)
    assert s.diff(Ecut,R) == 0  # exterior radius independence on this initial branch, not time conservation
    # At fixed xi, a nonzero spatial-normal scalar potential is possible at Ft=0.
    deltaF, dnF = s.symbols('deltaF dnF', nonzero=True)
    scalar_normal_potential = s.diff(lag.subs({Ft:0,shift[0]:0,shift[1]:0,shift[2]:0}),v[0]).subs(v[0],dnF)*deltaF
    assert scalar_normal_potential == -N*dnF*deltaF
    # Example of off-branch curl: theta_n=-F_n delta F; the two independent
    # boundary variations (delta F_n,delta F)=(1,0),(0,1) give a nonzero symplectic term.
    assert (-N*dnF*deltaF).diff(dnF).subs({deltaF:1,N:1}) == -1

    t = s.Symbol('t', real=True)
    f = s.Function('f')(*xyz)
    D1,D2 = lap(f),lap(lap(f))
    wave = f+q*t*t*D1/2+q*q*t**4*D2/24
    assert s.Poly(s.diff(wave,t,2)-q*lap(wave),t).nth(2) == 0
    Ft_wave = s.diff(wave,t)
    rho_t = s.Poly(s.expand(rho.subs(Ft,Ft_wave).subs(dict(zip(v,grad(wave))))),t)
    coeff2 = (D1**2+grad(f).dot(grad(D1)))/2
    coeff4 = D1*D2/6+grad(f).dot(grad(D2))/24+grad(D1).dot(grad(D1))/8
    assert s.expand(rho_t.nth(2)-q*coeff2) == 0
    assert s.expand(rho_t.nth(4)-q*q*coeff4) == 0
    w3 = normalized_difference([s.Integer(1),s.Integer(4),s.Integer(9)])
    assert w3 == s.Matrix([s.Rational(5,8),-1,s.Rational(3,8)])
    qrow = s.Matrix([[1,4,9]])
    assert sum(w3) == 0 and (qrow*w3)[0] == 0 and (qrow.applyfunc(lambda a:a*a)*w3)[0] == 15
    density = k*k*s.sin(k*s.sqrt(q)*t)**2/2
    examples = []
    for n in range(2,9):
        nodes = [s.Integer(i)**2 for i in range(1,n+1)]
        w = normalized_difference(nodes)
        polys = [s.Integer(1)]
        row_scales = [s.Integer(1)]
        for m in range(1,n):
            expr = density.diff(t,2*m).subs(t,0)
            scale = (-1)**(m+1)*2**(2*m-2)*k**(2*m+2)
            assert s.expand(expr-scale*q**m) == 0
            polys.append(expr.subs(k,1))
            row_scales.append(scale.subs(k,1))
        measurement = s.Matrix([[a.subs(q,node) for node in nodes] for a in polys])
        det = s.prod(row_scales)*s.prod(nodes[b]-nodes[a] for b in range(n) for a in range(b))
        delta, gap = measurement*w, sum(w_i/s.sqrt(q_i) for w_i,q_i in zip(w,nodes))
        assert measurement.det() == det != 0 and not any(delta[:-1]) and delta[-1] and gap
        examples.append({'N':n,'derivative_order':2*n-2,'constraint_density_difference':str(delta[-1]),
                         'normalized_entropy_response_difference':str(gap)})
    assert examples[1]['constraint_density_difference'] == '-60' and examples[1]['normalized_entropy_response_difference'] == '1/4'

    # B3 independent tree elimination; each species prepared separately before averaging.
    kap = s.Symbol('kappa', real=True)
    chain = s.Matrix([[1,kap,0],[kap,1,2*kap],[0,2*kap,1]])
    equal = (1-kap)*s.eye(3)+kap*s.ones(3)
    out = {}
    for name,Lmat in [('chain',chain),('equal_portal',equal)]:
        H = 2*Lmat
        values = []
        for i in range(3):
            Q = -g*s.eye(3)[:,i]
            h = H.inv()*Q
            Leff = sum(Q)/2+h.dot(Q)-h.dot(H*h)/2
            values.append(s.factor(-(N*Leff).diff(N)))
        gap = s.factor(w3.dot(s.Matrix(values)))
        assert s.cancel(gap-(23*kap**2*g**2/(32*(1-5*kap**2)) if name=='chain' else 0)) == 0
        assert s.cancel(gap.subs(g,0)) == 0 and gap.diff(kap).subs(kap,0) == 0
        out[name] = {'delta_rho':str(gap),'kappa2_coefficient':str(gap.diff(kap,2).subs(kap,0)/2),
                     'radial_determinant':str(s.factor(H.det()))}
    return {'B1_matter_source_and_history':examples,
            'B2_reduced_fixed_cut':{'energy':str(Ecut),'curl_status':'assumed on the archived restricted zero-momentum branch; not independently evaluated in this verifier','moment_gap_q_squared':15,
                                   'matter_at_boundary':'no matter term only with support away from cut (or suitable BC)'},
            'B3_tree_initial_readout':out}


def finite_record():
    q = s.Symbol('q',positive=True)
    t = s.Symbol('t',real=True)
    def wave(z):
        coeffs = s.symbols(z+'0:6')
        return sum(q**j * t**(2*j)*coeffs[j]/s.factorial(2*j) for j in range(6))
    Ft, Fi, Fj = wave('f').diff(t), wave('B'), wave('C')
    expressions = [(1-1/(2*q))*Ft**2, Fi*Fj, Ft*Fi, (Ft**2/q-Fi**2)/2,
                   -(1-1/q)*Ft**2,-(1-1/q)*Fi*Ft]
    polys = [s.Poly(s.expand(e),t) for e in expressions]
    rows = []
    for m in range(9):
        K = 0 if m==0 else m//2+1
        for poly in polys:
            for j in range(m+1):
                coefficient = s.Poly(poly.nth(j),q)
                assert coefficient.is_zero or coefficient.degree() <= K
        nodes = [s.Integer(i)**2 for i in range(1,K+3)]
        w = normalized_difference(nodes)
        assert sum(x for x in w if x>0) == 1 and sum(x for x in w if x<0) == -1
        assert all(sum(x*a**j for x,a in zip(w,nodes))==0 for j in range(K+1))
        gap = sum(x/s.sqrt(a) for x,a in zip(w,nodes))
        assert gap != 0
        rows.append({'jet_order':m,'degree_bound':K,'signed_response_gap':str(gap)})
    return rows