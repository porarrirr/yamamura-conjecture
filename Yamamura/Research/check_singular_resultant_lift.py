"""Exact first-lift resultant checks; no claim of universal prime selection."""
import random
from math import gcd
import sympy as sp

x = sp.Symbol('x')


def mod(poly, p):
    return sp.Poly(poly.as_expr(), x, modulus=p)


def lift(poly):
    return sp.Poly(poly.as_expr(), x, domain=sp.ZZ)


def divp(poly, p):
    assert all(int(a) % p == 0 for a in poly.all_coeffs())
    return sp.Poly.from_list([int(a)//p for a in poly.all_coeffs()], x, domain=sp.ZZ)


def monic_res(G, A):
    N = G.degree()
    cols = []
    for j in range(N):
        r = (A * sp.Poly(x**j, x, domain=G.domain)).rem(G)
        cols.append([int(r.nth(i)) for i in range(N)])
    return int(sp.Matrix(N, N, lambda i,j: cols[j][i]).det()) if N else 1


def lift_formula(G, A, p):
    g, a = mod(G, p), mod(A, p)
    H = g.gcd(a).monic()
    U, V = g.exquo(H), a.exquo(H)
    h, u, v = map(lift, (H, U, V))
    G1, A1 = divp(G-h*u, p), divp(A-h*v, p)
    B = U*mod(A1,p)-V*mod(G1,p)
    d, N = H.degree(), G.degree()
    c = (-1)**(d*(N-d))*monic_res(U,V)*monic_res(H,B) % p
    return d, c, H, U, V, B


def random_controls():
    rng = random.Random(20261209)
    count = good = singular = repeated = 0
    for p in (3,5,7,11,13):
        for _ in range(100):
            def randpoly(d, monic=False):
                return sp.Poly.from_list([1 if monic else rng.randrange(1,p)] +
                       [rng.randrange(-p,p) for _ in range(d)], x, domain=sp.ZZ)
            h = randpoly(rng.randrange(1,5), True)
            if rng.randrange(2):
                h *= h
            u, v = randpoly(rng.randrange(1,5), True), randpoly(rng.randrange(1,5))
            G = h*u+p*randpoly(h.degree()+u.degree()-1)
            A = h*v+p*randpoly(h.degree()+v.degree())
            d,c,H,U,V,B = lift_formula(G,A,p)
            R = monic_res(G,A)
            assert R % p**d == 0 and (R//p**d)%p == c
            assert (c != 0) == (H.gcd(B).degree()==0)
            count += 1; good += c != 0; singular += c == 0
            repeated += H.gcd(H.diff()).degree()>0
    print(f'random={count} exact_first={good} deeper={singular} repeated_gcd={repeated}')


def coeff(k, q, p, modulus):
    a, b = q, k
    g = gcd(a,b)
    a, b = a//g, b//g
    assert gcd(b,p)==1
    return a*pow(b,-1,modulus)%modulus


def actual_controls():
    # Use the leading digit to find unramified singular cases without
    # computing the degree-n resultant in the screening phase.
    hits = []; tried = 0
    for s in range(3,100,2):
        n=s*s; dy=1<<(n.bit_length()-1)
        if not (3*dy<=2*n<7*dy//2):
            continue
        for p in list(sp.primerange(5,50)):
            if n%p==0 or p>n: continue
            q=p
            while q*p<=n: q*=p
            m=n//q
            if m<2: continue
            Hm=sp.Poly(sum(pow(j,-1,p)*x**(j-1) for j in range(1,m+1)),x,modulus=p)
            # gcd(Hm,G_n), using X^n-1 and removing X-1 once.
            # pow via polynomial binary remainder
            def xp(k, f):
                a=sp.Poly(1,x,modulus=p); b=sp.Poly(x,x,modulus=p).rem(f)
                while k:
                    if k&1: a=(a*b).rem(f)
                    b=(b*b).rem(f); k//=2
                return a
            if Hm.degree()==0: continue
            H=Hm.gcd(xp(n,Hm)-sp.Poly(1,x,modulus=p)).monic()
            # G_n(1)=n is nonzero mod p, remove ALL X-1 factors.
            while H.degree()>0 and H.eval(1)%p==0: H=H.exquo(sp.Poly(x-1,x,modulus=p))
            if H.degree()==0: continue
            d=H.degree(); h=lift(H); M=p*p
            # Horner remainder modulo the monic lift, over Z/p^2.
            rem=sp.Poly(0,x,domain=sp.ZZ)
            for k in range(n,0,-1):
                rem=(rem*sp.Poly(x,x,domain=sp.ZZ)+sp.Poly(coeff(k,q,p,M),x,domain=sp.ZZ)).rem(h)
                rem=sp.Poly.from_list([int(v)%M for v in rem.all_coeffs()],x,domain=sp.ZZ)
            rem=(rem*sp.Poly(x,x,domain=sp.ZZ)+sp.Poly(q%M,x,domain=sp.ZZ)).rem(h)
            rem=sp.Poly.from_list([int(v)%M for v in rem.all_coeffs()],x,domain=sp.ZZ)
            a1=mod(divp(rem,p),p)
            good=H.gcd(a1).degree()==0
            tried+=1
            if good and d%2: hits.append((n,p,m,d,str(H.as_expr()),str(a1.as_expr())))
            if len(hits)>=3: break
        if len(hits)>=3: break
    print(f'actual_singular_screen={tried} odd_first_lift={hits}')
    assert hits
    n,p,q=25,11,11
    M=p*p
    G=sp.Poly(sum(x**j for j in range(n)),x,domain=sp.ZZ)
    A=sp.Poly(q+sum(coeff(k,q,p,M)*x**k for k in range(1,n+1)),x,domain=sp.ZZ)
    R=monic_res(G,A)%M
    assert R%p==0 and R!=0
    d,c,*_=lift_formula(G,A,p)
    assert d==1 and R//p==c
    print(f"direct n={n} p={p} resultant_mod_p2={R} normalized_unit={c}")


if __name__=='__main__':
    random_controls()
    actual_controls()
