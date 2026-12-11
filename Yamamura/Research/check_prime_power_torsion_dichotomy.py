"""All-depth candidate cuts for nonsplit prime-square harmonic torsion."""
from itertools import combinations
from math import lcm
from flint import fmpz, fmpz_mat, fmpz_poly, fmpz_mod_poly_ctx, nmod_poly
from sympy import factorint, primerange


def harmonic(b):
    L=lcm(*range(1,b+1))
    return [L//j for j in range(1,b+1)]


def rational_compound(b,ell):
    """Multiplication-by-x on the scaled integral monic polynomial."""
    a=harmonic(b)
    d=b-1
    A=a[-1]
    c=[a[j]*A**(d-j-1) for j in range(d)]
    C=fmpz_mat(d,d)
    for j in range(d-1):
        C[j+1,j]=1
    for j in range(d):
        C[j,d-1]=-c[j]
    sets=list(combinations(range(d),ell))
    E=fmpz_mat(len(sets),len(sets))
    for i,I in enumerate(sets):
        for j,J in enumerate(sets):
            E[i,j]=fmpz_mat([[C[u,v] for v in J] for u in I]).det()
        E[i,i]-=A**ell
    return abs(int(E.det()))


def newton_coeff(power_sums,k):
    e=[1]
    for r in range(1,k+1):
        q,rem=divmod(sum((-1)**(j-1)*e[r-j]*power_sums[j] for j in range(1,r+1)),r)
        assert not rem
        e.append(q)
    return e


def via_newton(b,ell):
    """Independent symmetric formula for the same compound determinant."""
    from math import comb
    a=harmonic(b)
    d=b-1
    A=a[-1]
    N=comb(d,ell)
    e=[1]+[(-1)**j*a[d-j]*A**(j-1) for j in range(1,d+1)]
    power=[d]
    for j in range(1,N*ell+1):
        t=sum((-1)**(i-1)*e[i]*power[j-i] for i in range(1,min(d,j-1)+1))
        if j<=d:
            t+=(-1)**(j-1)*j*e[j]
        power.append(t)
    trace=[N]+[newton_coeff([0]+[power[r*j] for j in range(1,ell+1)],ell)[ell]
               for r in range(1,N+1)]
    coeff=newton_coeff(trace,N)
    return abs(sum((-1)**r*coeff[r]*A**(ell*(N-r)) for r in range(N+1)))


def proved_factors(value):
    fs=[(int(p),int(e)) for p,e in fmpz(value).factor()]
    assert all(fmpz(p).is_prime() for p,e in fs)
    n=1
    for p,e in fs:
        n*=p**e
    assert n==value
    return fs


def shape_candidates(B):
    cuts={}
    for b in range(3,B+1):
        for ell in primerange(2,b):
            val=rational_compound(b,ell)
            assert val
            assert val==via_newton(b,ell)
            cuts[b,ell]=[p for p,e in proved_factors(val) if p>b]
    return cuts


def norm_one_factors(b,p,ell):
    """If degree f occurs then ell must divide f."""
    C=fmpz_mod_poly_ctx(p)
    g=C(harmonic(b))
    X=C([0,1])
    u,fs=g.factor()
    product=C([int(u)])
    for h,mult in fs:
        product*=h**mult
        f=h.degree()
        assert X.pow_mod(p**f,h)==X%h
        for q in factorint(f):
            assert (X.pow_mod(p**(f//int(q)),h)-X).gcd(h).degree()==0
    assert product==g
    for h,mult in fs:
        f=h.degree()
        if f<=1 or f%ell:
            continue
        if ell!=next(iter(factorint(f))):
            continue
        if X.pow_mod((p**f-1)//(p-1),h)!=1:
            continue
        yield h,mult



def order(h,budget):
    X=h.context()([0,1])
    assert X.pow_mod(budget,h)==1
    for p,e in proved_factors(budget):
        while budget%p==0 and X.pow_mod(budget//p,h)==1:
            budget//=p
    return budget


def band(n,p):
    P=p
    if n<P:
        return 0
    while P*p<=n:
        P*=p
    return n//P


def candidates(b,p,ell,relative_even=False):
    for h,m in norm_one_factors(b,p,ell):
        f=h.degree()
        bound=(p**f-1)//(p-1)
        if relative_even:
            bound=p**(f//2)+1
            if h.context()([0,1]).pow_mod(bound,h)!=1:
                continue
        yield b,p,f,order(h,bound)


def actual_high_power():
    """Strict Q3 n=3^54, p=11, in Band 5. Lift only the active Phi_3 factor."""
    n=3**54
    p,e=11,24
    P=p**e
    assert 3*2**85<=2*n and 4*n<7*2**85 and band(n,p)==5
    H=nmod_poly(harmonic(5),p)
    assert H==nmod_poly([7,1],p)**2*nmod_poly([1,1,1],p)
    assert pow(4,n,p)!=1
    X=nmod_poly([0,1],p*p)
    h=nmod_poly([1,1,1],p*p)
    A=nmod_poly([P],p*p)
    # Independent actual denominator loop at the first two retained strata.
    jump=P//p
    for j in range(jump,n+1,jump):
        unit=j
        coef=P
        while unit%p==0:
            unit//=p
            coef//=p
        A=(A+coef*pow(unit,-1,p*p)*X.pow_mod(j,h))%h
    assert list(A.coeffs())==[44,66]
    u,v=(int(A[j])//p for j in range(2))
    norm=(u*u-u*v+v*v)%p
    assert norm==6 and pow(norm,5,p)==10
    return n,norm


def replay():
    rows=[]
    cuts=shape_candidates(9)
    for (b,ell),ps in cuts.items():
        for p in ps:
            rows.extend(candidates(b,p,ell))
    odd=[]
    for b,p,f,d in rows:
        fs=proved_factors(d)
        if len(fs)==1 and fs[0][0]>2:
            q,j=fs[0]
            odd.append((b,p,f,d,q,band(q*q,p)))
    assert odd==[(5,11,2,3,3,0),(6,19,2,5,5,1),
                 (7,17,2,9,3,0),(7,43,5,3500201,3500201,1)]
    even=[]
    for b in range(10,15):
        a=harmonic(b)
        A,B=fmpz_poly(a),fmpz_poly(a[::-1])
        V=abs(int(A.resultant(B)))
        for p,_ in proved_factors(V):
            if p>b:
                even.extend(candidates(b,p,2,True))
    assert (10,11,2,3) in even
    for b,p,f,d in even:
        fs=proved_factors(d)
        if len(fs)==1 and fs[0][0]>2:
            assert band(fs[0][0]**2,p)!=b
    print(len(cuts),"compound identities,",sum(map(len,cuts.values())),"large-prime cuts,",
          len(rows),"norm-one rows; prime-power candidates",odd)
    print(len(even),"reciprocal rows across Bands 10–14;",actual_high_power())


if __name__=="__main__":
    replay()
