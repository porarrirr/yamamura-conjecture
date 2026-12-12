"""Exact finite-field replay of the half-tower inversion character criterion."""
from sympy import Poly, Symbol, primerange
from sympy.polys.galoistools import gf_pow_mod, gf_compose_mod
from sympy.polys.domains import ZZ

X = Symbol("X")


def coefficients(P,p):
    return [int(c)%p for c in P.all_coeffs()]


def as_poly(a,p):
    return Poly.from_list(a,X,modulus=p)


def lc(x,p):
    return pow(x%p,(p-1)//2,p)


def split_root(q,p):
    D=(q if q%4==1 else -q)
    return next(t for t in range(1,p) if (t*t-D)%p==0)


def gaussian(q,p):
    tau=split_root(q,p)
    S=Poly(sum(X**j for j in range(q)),X,modulus=p)
    J=Poly(sum((1 if lc(j,q)==1 else -1)*X**j for j in range(1,q)),X,modulus=p)
    P,Q=S.gcd(J-tau),S.gcd(J+tau)
    assert P.degree()==Q.degree()==(q-1)//2 and P*Q==S
    return P,Q


def harmonic(p,b):
    return Poly(sum(pow(j,-1,p)*X**(j-1) for j in range(1,b+1)),X,modulus=p)


def bands(n,p):
    P=1
    while P*p<=n:
        P*=p
    return n//P


def is_q3(n):
    N=1<<(n.bit_length()-1)
    return 6*N<=4*n<7*N


def criterion(q,a,p,K):
    s=q**a
    odd=0
    _, factors=K.factor_list()
    for F,m in factors:
        d=F.degree()
        f=coefficients(F,p)
        xp=gf_pow_mod([1,0],s%(p**d-1),f,p,ZZ)
        for k in range(d):
            if xp==gf_pow_mod([1,0],p**k%(p**d-1),f,p,ZZ):
                break
        else:
            for k in range(d):
                if xp==gf_pow_mod([1,0],(-p**k)%(p**d-1),f,p,ZZ):
                    break
            else:
                return None
            if gf_pow_mod([1,0],(s+1)//2%(p**d-1),f,p,ZZ)==[1]:
                odd+=d*m
    return lc(-1,p) if q%4==3 and s%4==1 and odd%2 else 1


def oriented(q,a,p,K):
    if K.degree()==0:
        return [1,1]
    f=coefficients(K.monic(),p)
    Qs=gaussian(q,p)
    out=[]
    for Q in Qs:
        u=1
        for i in range(2*a):
            e=gf_pow_mod([1,0],q**i,f,p,ZZ)
            pol=as_poly(gf_compose_mod(coefficients(Q,p),e,f,p,ZZ),p)
            # Use a determinant in the small K algebra, independent of
            # any factorization or root order used by criterion().
            u=u*int(K.monic().resultant(pol))%p
        out.append(lc(u,p))
    return out


def exact_heights(q,a,p,b):
    # Verify the original coordinate convention directly when all layers are small.
    d=q**(2*a)
    n=d
    P=1
    while P*p<=n:
        P*=p
    assert b==n//P
    assert a==1
    # Work in F_p[X]/Phi_q to read the two embeddings simultaneously.
    # For the small checks (a=1), the relative power is computed by
    # explicitly multiplying all conjugates before reducing exponents.
    S=Poly(sum(X**j for j in range(q)),X,modulus=p)
    labels=gaussian(q,p)
    rel=Poly(1,X,modulus=p)
    for j in (1,2):
        D=q**j
        Phi=Poly(sum(X**(k*(D//q)) for k in range(q)),X,modulus=p)
        out=Poly(1,X,modulus=p)
        for h in range(1,D):
            if h%q and lc(h,q)==1:
                u=Poly(sum(pow(i,-1,p)*X**((i*P*h)%D) for i in range(1,b+1)),X,modulus=p)
                out=(out*u).rem(Phi)
        a0=Poly(sum(int(c)*X**(i//(D//q)) for (i,),c in out.terms()
                    if i%(D//q)==0),X,modulus=p)
        assert all(i%(D//q)==0 for (i,),c in out.terms())
        rel=(rel*a0).rem(S)
    # Remainders of a rational scalar should be constants; only its
    # character is predicted, so also accept a nonconstant on a label
    # only after squareness in all its linear/algebraic factors.
    answer=[]
    for label in labels:
        R=rel.rem(label)
        # E element, hence a scalar on each Gaussian label.
        assert R.degree()<=0
        answer.append(lc(int(R.nth(0)),p))
    return answer


def main():
    used=skipped=negative=0
    for q in primerange(5,150):
        D=q if q%4==1 else -q
        for a in range(1,9):
            n=q**(2*a)
            if not is_q3(n):
                continue
            for p in primerange(3,55):
                if p==q or lc(D,p)!=1:
                    continue
                b=bands(n,p)
                if not 2<=b<=9:
                    continue
                K=harmonic(p,b)
                pred=criterion(q,a,p,K)
                if pred is None:
                    skipped+=1
                    continue
                assert oriented(q,a,p,K)==[pred,pred],(q,a,p,b)
                used+=1
                negative+=pred!=1
    for q,a,p,b,sgn in [(229,1,11,3,1),(461,1,43,2,1),
                        (107,14,11,3,-1),(127,10,11,2,-1),(29,1,7,2,1),
                        (13,9,43,2,1),(7,6,11,5,1),
                        (83,1,7,2,1),(239,1,11,3,1),(59,1,41,2,1)]:
        n=q**(2*a)
        assert is_q3(n) and bands(n,p)==b
        K=harmonic(p,b)
        assert criterion(q,a,p,K)==sgn%p
        assert oriented(q,a,p,K)==[sgn%p]*2
    # Exact unsqueezed cyclotomic conjugate products.
    for q,p,b in [(7,11,4),(11,3,1)]:
        if lc((q if q%4==1 else -q),p)==1 and bands(q*q,p)==b:
            assert exact_heights(q,1,p,b)==oriented(q,1,p,harmonic(p,b))
    # A singleton upper order-2 at 239² is not one of k=6,30,54.
    assert all(lc(k*239**2-1,11)!=10 for k in (6,30,54))
    assert lc(78*239**2-1,11)==10
    # Upper order-1 at 83² requires a nonzero residue modulo the new mark 7.
    assert all(lc(k*83**2+1,7)!=1 for k in (6,18,30))
    assert lc(42*83**2+1,7)==1
    print(used,"oriented rows",negative,"negative",skipped,"outside criterion;",
          "10 fixed anchors, 2 unsqueezed controls and 2 singleton cut checks")


if __name__=="__main__":
    main()
