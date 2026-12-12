"""Exact odd rational packet valuation at n=53361, d=33; no packet-overlap claim."""
from functools import reduce
from math import gcd
from flint import fmpq, fmpz, fmpz_poly, nmod_poly
from sympy import jacobi_symbol, n_order, primerange
from check_angular_trace_probes import character, leading, phi, tame

N, D = 53361, 33


def automorphism(A, g, C):
    c = [0]*D
    for j,v in enumerate(A.coeffs()):
        c[j*g%D] = v
    return fmpz_poly(c)%C


def cleared_coefficients(n, d):
    L = fmpz(1)
    for p in primerange(2,n+1):
        t = p
        while t*p <= n:
            t *= p
        L *= t
    c = [fmpz(0) for _ in range(d)]
    c[0] = L
    for j in range(1,n+1):
        c[j%d] += L//j
    return c


def through_degree():
    # a=3, b=1: pure 11 versus mixed 33. It toggles only p=11.
    vals = {}
    contacts = []
    for p in primerange(3,N+1):
        m,k = tame(D,p)
        R,b,nu = leading(N,m,p)
        if k:
            vals[p] = (m,R,character(R,p))
            assert R
        if R == 0:
            assert not k
            h = nmod_poly([0]+[pow(j,-1,p) for j in range(1,b+1)],p)
            G = nmod_poly(phi(D),p).gcd(h)
            X = nmod_poly([0,1],p)
            for f,_ in G.factor()[1]:
                # Both weights are units. Equality of Euler signs suffices at all depths.
                u = (1-X.pow_mod(3,f))%f
                v = (1-X)%f
                e = (p**f.degree()-1)//2
                cu,cv = u.pow_mod(e,f),v.pow_mod(e,f)
                assert cu == cv and cu
            contacts.append((p,b,str(G)))
    assert vals == {3:(11,2,-1),11:(3,8,-1)}
    assert contacts == [(20857,2,'x + 2')]
    assert character(3,11)==1
    print("ramified marks and the only low contact", vals, contacts,flush=True)


def full_band2_witness():
    from sympy import isprime
    p = 20857
    assert isprime(p) and N%p and 2*p < N < 3*p
    assert n_order(-2,p)==33 and N%33==0
    P = p*p
    a = -2
    z = (a-(pow(a,33,P)-1)*pow(33*pow(a,32,p),-1,p))%P
    assert pow(z,33,P)==1 and z%p==p-2
    # The degree-n stationary polynomial is separable and H_2 has one nonzero root.
    X = nmod_poly([0,1],p)
    G = nmod_poly([1]*N,p)
    h = X+pow(2,-1,p)*(X*X)
    assert G.gcd(h)==X+2
    table = [p]+[pow(j//p,-1,P) if j%p==0 else p*pow(j,-1,P)
                 for j in range(1,N+1)]
    v = 0
    for c in reversed(table):
        v=(v*z+c)%P
    folded=[0]*33
    for j,c in enumerate(table):
        folded[j%33]=(folded[j%33]+c)%P
    w=sum(c*pow(z,j,P) for j,c in enumerate(folded))%P
    assert v==w and v%p==0 and v!=0
    print("independent full valuation-one witness",p,z,v//p,flush=True)
    return z,v//p


def exact_content():
    C = fmpz_poly(phi(D))
    A = fmpz_poly(cleared_coefficients(N,D))%C
    H = [g for g in range(1,D) if gcd(g,D)==1 and jacobi_symbol(g,D)==1]
    assert len(H)==10
    g = next(g for g in H if n_order(g,D)==5)
    powg = [pow(g,j,D) for j in range(5)]
    assert set([*powg,*[(-a)%D for a in powg]])==set(H)
    B = fmpz_poly([1])
    for a in powg:
        B = (B*automorphism(A,a,C))%C
    B = (B*automorphism(B,D-1,C))%C
    assert reduce(fmpz.gcd,B.coeffs(),fmpz(0))==1
    assert all(automorphism(B,g,C)==B for g in H)

    G = fmpz_poly([int(jacobi_symbol(j,D)) for j in range(D)])%C
    assert (G*G)%C == fmpz_poly([D])
    j = next(j for j in range(1,D) if G[j])
    b = fmpq(B[j],G[j])
    a = fmpq(B[0])-b*int(G[0])
    assert all(fmpq(B[j])==(a if j==0 else 0)+b*int(G[j]) for j in range(D))
    W = a*a-33*b*b
    assert W.denominator==1 and W>0
    W = W.numerator
    print("exact relative content 1; rational norm bits",W.bit_length(),flush=True)
    stripped = W
    low = []
    for p in primerange(2,N+1):
        v=0
        while stripped%p==0:
            stripped//=p
            v+=1
        if v:
            low.append((p,v))
    assert not stripped.is_square()
    print("direct high norm nonsquare, exact low valuations",low,flush=True)

    for p in [65537,1000003,1000033]:
        C0=nmod_poly(phi(D),p)
        L=1
        for q in primerange(2,N+1):
            k=q
            while k*q<=N:k*=q
            L=L*k%p
        cc=[0]*D
        cc[0]=L
        for k in range(1,N+1):
            cc[k%D]=(cc[k%D]+L*pow(k,-1,p))%p
        base=nmod_poly(cc,p)%C0
        val=nmod_poly([1],p)
        for g in H:
            mod=[0]*D
            for j,v in enumerate(base.coeffs()):
                mod[j*g%D]=int(v)
            val=(val*nmod_poly(mod,p))%C0
        assert val==nmod_poly([int(v%p) for v in B.coeffs()],p)
        assert int(C0.resultant(base))==int(W%p)
    return W


if __name__=="__main__":
    from sys import argv
    through_degree()
    W=exact_content()
    full_band2_witness()
    if "--locate" in argv:
        limit=int(argv[argv.index("--locate")+1])
        for p in primerange(N+1,limit+1):
            if p%D==1 and W%p==0:
                v,a=0,W
                while a%p==0:
                    a//=p
                    v+=1
                print("completely split primitive candidate",p,"valuation",v,flush=True)
    print("three independent residue norm checks passed",flush=True)
