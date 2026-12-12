"""Translated Euler jets, extra torsion layer, and independent cyclotomic controls."""
from math import prod
from flint import fmpz_poly, nmod_poly
from sympy import n_order, primerange


def radical(P):
    return P // P.gcd(P.derivative())


def block_control(p, a, t, I, Q, inv):
    C = nmod_poly([pow(prod(a+t*j+i for i in I) % p, -1, p) for j in range(Q)], p)
    G = nmod_poly([], p)
    for i in I:
        G = G.gcd(nmod_poly([inv[a+t*j+i] for j in range(Q)], p))
    D = C
    J = C.gcd(C)
    for _ in range(1, len(I)):
        D = D.derivative()
        J = J.gcd(D)
    assert G == J
    nxt = J.gcd(D.derivative())
    geom = nmod_poly([1]*Q, p)
    assert radical(nxt) == radical(J).gcd(geom)
    assert nxt.gcd(D.derivative().derivative()).is_one()


def bound(t, q, r, m, f, extra=True):
    return ((t-r+int(extra and m > 1 and q % m == 0))*f <= q-1 and
            (not r or (r+int(extra and m > 1 and (q+1) % m == 0))*f <= q))


def cyclo(p, d):
    return nmod_poly([int(c) for c in fmpz_poly.cyclotomic(d).coeffs()], p)


def main():
    blocks = cuts = digit_hits = odd_hits = pairs = 0
    for p in primerange(5, 68):
        inv = [0]+[pow(i, -1, p) for i in range(1,p)]
        sectors = {}
        for t in range(1,min(10,p)):
            sectors[t] = []
            for m in range(1,28):
                if t*m % p == 0:
                    continue
                f = 1 if m == 1 else int(n_order(p,m))
                D = 1 if t*m == 1 else int(n_order(p,t*m))
                if D == t*f:
                    sectors[t].append((m,f,cyclo(p,t*m)))
        for a in range(p-1):
            for b in range(a+1,p):
                E = None
                for t, sector in sectors.items():
                    q,r = divmod(b-a,t)
                    if q == 0:
                        continue
                    if t <= 6:
                        block_control(p,a,t,range(r+1,t+1),q,inv)
                        blocks += 1
                        if r:
                            block_control(p,a,t,range(1,r+1),q+1,inv)
                            blocks += 1
                    for m,f,Phi in sector:
                        if bound(t,q,r,m,f,False) and not bound(t,q,r,m,f):
                            if E is None:
                                E = nmod_poly([0]+inv[a+1:b+1],p)
                            assert E.gcd(Phi).is_one()
                            cuts += 1
        for t, sector in sectors.items():
            if t < 2:
                continue
            for m,f,Phi in sector:
                for M,_ in Phi.factor()[1]:
                    H = nmod_poly([],p)
                    x = nmod_poly([0,1],p) % M
                    power = x
                    hits = [0]
                    for b in range(1,p):
                        H = (H+power*inv[b]) % M
                        if H.is_zero():
                            for a in hits:
                                q,r = divmod(b-a,t)
                                assert bound(t,q,r,m,f)
                                if t%2:
                                    h = t//2
                                    assert b-a >= t*(h+1)*f+h+1
                                pairs += 1
                            hits.append(b)
                            digit_hits += 1
                            odd_hits += t%2
                        power = (power*x) % M

    # Genuine translated positive control with an extra torsion layer.
    p,a,b,t=31,5,25,2
    inv=[0]+[pow(i,-1,p) for i in range(1,p)]
    M=nmod_poly([1,0,1],p)
    assert M.factor()[1] == [(M,1)]
    assert (nmod_poly([0]+inv[a+1:b+1],p) % M).is_zero()
    C=nmod_poly([pow(((a+2*j+1)*(a+2*j+2))%p,-1,p) for j in range(10)],p)
    L=nmod_poly([1,1],p)
    assert (C % L**3).is_zero() and not (C % L**4).is_zero()
    # Actual H_b zero in one degree-two conductor-12 orbit.
    p,b=103,102
    M=nmod_poly([46,0,1],p)
    assert M.factor()[1] == [(M,1)] and (cyclo(p,12) % M).is_zero()
    assert (nmod_poly([0]+[pow(i,-1,p) for i in range(1,b+1)],p) % M).is_zero()

    for s,p,e,t,m in [(7095,13,6,3,3),(459,23,3,3,3),(14835,47,4,3,15)]:
        n=s*s
        b=n//p**e
        k=n.bit_length()-1
        f=int(n_order(p,m))
        q,r=divmod(b,t)
        assert 3*2**k<=2*n and 4*n<7*2**k and n%(t*m)==0 and s%2
        assert p**e<=n<p**(e+1) and n_order(p,t*m)==t*f
        assert bound(t,q,r,m,f,False) and not bound(t,q,r,m,f)
        H=nmod_poly([0]+[pow(i,-1,p) for i in range(1,b+1)],p)
        assert H.gcd(cyclo(p,t*m)).is_one()
        print("anchor",s,p,e,b,t,q,r,m,f)
    print("shifted blocks / bonus cyclotomic cuts / positive digit hits / odd t / pairs:",
          blocks,cuts,digit_hits,odd_hits,pairs)


if __name__ == "__main__":
    main()
