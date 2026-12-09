#!/usr/bin/env python3
"""Exact quadratic content and dyadic digits for Q3 imaginary prime powers."""
from math import prod
import sys

from flint import ctx, fmpz, fmpz_mod_poly_ctx, fmpz_poly, nmod_poly
from sympy import factorint, jacobi_symbol, primerange, primitive_root


def orbit(poly, d, q, make, h, count, project=True, chunk_width=None):
    stride = d // q
    phi = make([int(i % stride == 0) for i in range(d - stride + 1)])

    def reduce(poly):
        if make is not fmpz_poly:
            return poly % phi
        # Reduce first modulo X^d-1, then remove the last residue block
        # using X^(d-stride) = -(1+X^stride+...+X^(d-2*stride)).
        degree = poly.degree()
        if degree < d-stride:
            return poly
        assert degree <= 2*d-2
        a = poly.coeffs() + [0] * (max(d, degree+1) - degree - 1)
        for j in range(d, degree+1):
            a[j-d] += a[j]
        for j in range(stride):
            c = a[d-stride+j]
            if c:
                for i in range(q-1):
                    a[i*stride+j] -= c
        return make(a[:d-stride])

    def shift(B, z):
        a = [0] * d
        for j, c in enumerate(B.coeffs()):
            a[j * z % d] = c
        return reduce(make(a))

    A = reduce(poly)

    def prod(k):
        if k == 1:
            return A
        t = k // 2
        B = prod(t)
        C = reduce(B * shift(B, pow(h, t, d)))
        if k % 2:
            C = reduce(C * shift(A, pow(h, 2*t, d)))
        return C

    if project and make is fmpz_poly and count == q and d > q:
        # Last multiplication in Q[X]/Phi_d(X). For d/q divisible by q,
        # Phi_d(X)=Phi_(d/q)(X^q). Write Y=X^q and retain only the
        # coefficient of X^0 in the power basis over Q[Y]/Phi_(d/q).
        # The full product is the relative norm, hence fixed and
        # supported entirely in that coefficient. This avoids forming
        # its dense high-bit expansion in X.
        assert pow(h,q,d)==1 and h%d!=1
        t=q//2
        B=prod(t)
        if d>=1000:print("last projected norm split",d,"x",q,flush=True)
        C=shift(B,pow(h,t,d))
        T=shift(A,pow(h,2*t,d))
        if d>=6000 and chunk_width is None:
            chunk_width=512
        if chunk_width is not None:
            # The final unprojected narrow multiplication can itself peak
            # high in FLINT. Stream its convolution into X^d-1 blocks;
            # use only one short product at a time.
            width=chunk_width
            blocks=[(i,make([T[j] for j in range(i,min(i+width,len(T)))]))
                    for i in range(0,len(T),width)]
            aa=[fmpz(0)]*d
            for i in range(0,len(C),width):
                tail=make([C[j] for j in range(i,min(i+width,len(C)))])
                for k,short in blocks:
                    for j,c in enumerate((tail*short).coeffs()):
                        aa[(i+k+j)%d]+=c
            del C,T,blocks
            for j in range(stride):
                c=aa[d-stride+j]
                if c:
                    for i in range(q-1):
                        aa[i*stride+j]-=c
            C=make(aa[:d-stride])
            del aa
        else:
            C=reduce(C*T)
            del T
        ds=d//q
        small_phi=make([int(i%(ds//q)==0) for i in range(ds-ds//q+1)])
        Y=make([0,1])
        def block(P,r):
            return make([P[r+i*q] for i in range(ds-ds//q)])
        result=block(B,0)*block(C,0)%small_phi
        for r in range(1,q):
            result=(result+Y*block(B,r)*block(C,q-r))%small_phi
        a=[0]*(q*len(result))
        a[::q]=result.coeffs()
        return make(a)
    return prod(count)


def half_orbit_direct(poly, d, q, make):
    g = int(primitive_root(d))
    degree = d - d // q
    assert all(pow(g, degree // p, d) != 1 for p in map(int, factorint(degree)))
    return orbit(poly, d, q, make, g*g % d, degree//2)


def half_orbit_tower(poly, d, q, make):
    while d > q:
        h = 1 + d//q
        assert pow(h, q, d) == 1 and h % d != 1
        poly = orbit(poly,d,q,make,h,q)
        assert all(not c for i,c in enumerate(poly.coeffs()) if i % q)
        poly = make(poly.coeffs()[::q])
        d //= q
    return half_orbit_direct(poly,q,q,make)


def combine(a, b, q):
    x, y = a
    z, t = b
    return x*z - ((q+1)//4)*y*t, x*t + y*z + y*t


def coeffs(poly, q, d):
    stride = d // q
    assert q % 4 == 3
    # omega = 1 + sum of the nonzero quadratic-residue powers;
    # its support has no exponent d-stride because -1 is a nonresidue.
    b = poly[stride]
    a = poly[0] - b
    assert all(poly[j] == (a+b if j == 0 else
                           (b if j%stride == 0 and pow(j//stride, (q-1)//2, q) == 1 else 0))
               for j in range(d-stride))
    return a, b


def shape(q, e):
    n = q**e
    M = 1 << (n.bit_length()-1)
    assert e >= 2 and e % 2 == 0 and 6*M <= 4*n < 7*M and M >= 8
    return n, M


def dyadic(q, e):
    n, M = shape(q, e)
    C = fmpz_mod_poly_ctx(8)
    # Compute directly from all coefficients of M*F_n using their 2-parts,
    # then divide out the leading monomial X^M modulo X^d-1.
    terms = [(0, M)]
    for j in range(1, n+1):
        v = j & -j
        if M // v < 8:
            terms.append((j, M//v * pow(j//v, -1, 8)))
    T = (1,0)
    want = (3 if q==3 or q%24 in (19,23) else 7)
    for j in range(1, e+1):
        d = q**j
        row = [0] * d
        for i, c in terms:
            row[(i-M)%d] += c
        tower = half_orbit_tower(C(row),d,q,C)
        a,b = coeffs(tower,q,q)
        w = int(a) % 8,int(b) % 8
        assert tuple(int(c) for c in coeffs(half_orbit_direct(C(row),d,q,C),q,d)) == w
        T = tuple(x%8 for x in combine(T,w,q))
        if (q != 3 and j >= 2) or (q == 3 and j >= 3):
            assert tuple(x%8 for x in w) == (5,0)
    assert T == (want,0)
    return want


def exact_stack(n, q, e, verbose=False):
    M = 1 << (n.bit_length()-1)
    assert 6*M <= 4*n < 7*M and 2 <= e and e % 2 == 0 and n % q**e == 0

    def maximum_power(p):
        z = p
        while z*p <= n:
            z *= p
        return z

    L = prod((maximum_power(int(p)) for p in primerange(2, n+1)), start=fmpz(1))
    dmax = q**e
    folded = [fmpz(0)]*dmax
    folded[0] = L
    for k in range(1,n+1):
        folded[k%dmax] += L//k
    T = (fmpz(1),fmpz(0))
    for j in range(1,e+1):
        d = q**j
        row = [fmpz(0)]*d
        for k,c in enumerate(folded):
            row[(k-M)%d] += c
        T = combine(T,coeffs(half_orbit_tower(fmpz_poly(row),d,q,fmpz_poly),q,q),q)
        if verbose:
            print("exact conductor",d,"done",flush=True)
    return T, folded


def exact(q,e):
    n, _ = shape(q, e)
    (a,b), folded = exact_stack(n,q,e,True)
    g = a.gcd(b)
    P = a*a+a*b+((q+1)//4)*b*b
    square = P.isqrt()**2 == P
    assert g%2 and g%q and (a%8,b%8)==(dyadic(q,e),0)
    print("n / coefficient bits / norm bits:",n,abs(a).bit_length(),abs(b).bit_length(),P.bit_length(),flush=True)
    print("content bit length / (q/content) / norm square:",g.bit_length(),int(fmpz(q).jacobi(g)),square,flush=True)
    if q == 7 and e == 2:
        psi = fmpz_poly([1]*n)
        assert psi.resultant(fmpz_poly(folded)) == P
    controls = {
        (3, 8): (31009629, 31009630, 62019260),
        (59, 2): (8704581, 8704579, 17409163),
        (79, 2): (28072321, 28072319, 56144642),
    }
    if (q,e) in controls:
        assert g == 1 and not square
        assert (abs(a).bit_length(),abs(b).bit_length(),P.bit_length()) == controls[q,e]
        for p in (1000000007, 1000000009, 2147483647):
            psi_p = nmod_poly([1]*n,p)
            direct_p = psi_p.resultant(nmod_poly([int(z%p) for z in folded],p))
            assert int(direct_p) == int(P%p)
        print("three independent direct modular resultants PASS",flush=True)
    return g,P


def composite_block(n):
    q = 3
    (a,b), folded = exact_stack(n,q,2)
    g = a.gcd(b)
    g0 = g
    k = 0
    while g0%q == 0:
        g0 //= q
        k += 1
    Q = q**k
    residue = (a//Q + (b//Q)*pow(2,-1,q)) % q
    eta = int(residue.jacobi(q))
    symbol = int(fmpz(q).jacobi(g0))
    P = a*a+a*b+b*b
    assert fmpz_poly([1]*9).resultant(fmpz_poly(folded)) == P
    assert (a%8,b%8) == (3,0)
    assert P.isqrt()**2 != P and (eta == 0 or symbol != eta*(-1)**(k+1))
    return int(g),k,eta,symbol


def depth(n,p,a,G):
    f=G.degree()
    for k in range(2,12):
        m=p**k
        C=fmpz_mod_poly_ctx(m)
        B=C([int(c) for c in G.coeffs()])
        x=C([0,1])
        exp=p**(f*((k+f-2)//f))
        y=x.pow_mod(exp,B)
        assert y.pow_mod(n,B).is_one()
        z=y.pow_mod(pow(p**a,-1,n),B)
        step=p**max(0,a-k+1)
        r=z.pow_mod(step,B)
        coeff=[]
        for i in range(1,n//step+1):
            j=i*step; u=j; w=p**a
            while u%p==0: u//=p;w//=p
            coeff.append((w*pow(u,-1,m))%m)
        V=C([p**a]+coeff).compose_mod(r,B)
        if not V.is_zero():
            d=min(next(i for i in range(k) if int(c)%p**(i+1)) for c in V.coeffs() if c)
            assert d>0
            return d
    raise ArithmeticError("increase exact depth",p,G)

def below(q,e):
    n,_=shape(q,e)
    rows=[]; count=0
    for pp in primerange(3,n//2+1):
        p=int(pp)
        if p==q or jacobi_symbol(q,p)!=-1: continue
        count+=1
        M=p;a=1
        while M*p<=n: M*=p;a+=1
        x=nmod_poly([0,1],p)
        H=nmod_poly([pow(j,-1,p) for j in range(1,n//M+1)],p)
        D=H.gcd(x.pow_mod(n,H)-1)
        if D.degree()<=0: continue
        totals={}; details=[]
        for G,_ in D.factor()[1]:
            if G==x-1:continue
            d=n
            while x.pow_mod(d//q,G).is_one():d//=q
            inert=(p%4==1)
            dep=depth(n,p,a,G)
            f=G.degree()
            if inert:
                assert f%2==0
                label=0
            else:
                assert f%2==1
                r=x.pow_mod(d//q,G)
                gauss=nmod_poly([],p)
                for u in range(1,q):
                    gauss=(gauss+(1 if pow(u,(q-1)//2,q)==1 else -1)*r.pow_mod(u,G))%G
                assert gauss.degree()==0 and int(gauss[0])**2%p==(-q)%p
                label=int(gauss[0])
            totals[label]=totals.get(label,0)+dep*(f//2 if inert else f)
            details.append((d,f,dep,label))
        gval=totals.get(0,0) if p%4==1 else min(totals.values()) if len(totals)==2 else 0
        if details: rows.append((p,gval,details))
    return count,rows


if __name__ == "__main__":
    ctx.threads=2
    if len(sys.argv)>1:
        exact(int(sys.argv[1]),int(sys.argv[2]) if len(sys.argv)>2 else 2)
    else:
        for q,e in [(3,8),(7,2),(59,2),(79,2),(83,2),(163,2),(167,2)]:
            print(q,e,dyadic(q,e),flush=True)
        for q,d in [(3,9),(3,27),(5,25),(7,49)]:
            pol=fmpz_poly([((37*k+11*k*k+4)%101)-50 for k in range(d)])
            gen=1+d//q
            direct=orbit(pol,d,q,fmpz_poly,gen,q,False)
            assert orbit(pol,d,q,fmpz_poly,gen,q)==direct
            assert orbit(pol,d,q,fmpz_poly,gen,q,chunk_width=5)==direct
        g, P = exact(7, 2)
        assert g == 1 and P.bit_length() == 3425 and P.isqrt()**2 != P
        cases = [
            (3, 8, 233, [(487, 0, [(243, 1, 1, 465)])]),
            (7, 2, 5, []),
            (59, 2, 141, [(827, 0, [(59, 1, 1, 57)])]),
            (79, 2, 232, []),
            (83, 2, 240, [(167, 0, [(83, 1, 1, 90)])]),
            (163, 2, 783, []),
            (167, 2, 809, []),
            (223, 2, 1382, []),
            (227, 2, 1408, []),
            (239, 2, 1559, [(479, 0, [(239, 1, 1, 146)])]),
        ]
        for q, e, count, rows in cases:
            assert below(q, e) == (count, rows)
        print("all below-degree marked content rows PASS", flush=True)
        assert composite_block(441) == (1,0,1,1)
        assert composite_block(13689) == (891,4,1,1)
        print("composite q=3 block and ramification-normalized sign PASS", flush=True)
