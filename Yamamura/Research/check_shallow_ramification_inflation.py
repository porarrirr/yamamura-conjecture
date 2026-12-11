"""Exact finite tests for the shallow transfer and its strict-Q3 towers."""
from math import isqrt, lcm
from flint import fmpz_poly, nmod_poly


def level(n,p):
    e=0
    while n>=p:
        n//=p
        e+=1
    return e


def peel(a,p):
    assert a
    v=0
    while a%p==0:
        a//=p
        v+=1
    return v,a


def char(a,p):
    return -1 if pow(a%p,(p-1)//2,p)==p-1 else 1


def local_exact(n,p):
    D=lcm(*range(1,n+1))
    F=fmpz_poly([D]+[D//j for j in range(1,n+1)])
    A=fmpz_poly([1]*n)
    u,U=peel((-1)**((n-1)//2)*n*int(A.resultant(F)),p)
    v,V=peel(D,p)
    return (u-(n-1)*v)%2,char(U*pow(V,-(n-1),p),p)


def precision_poly(n,p,k,d):
    """p^e F_n mod p^k and Phi_d; evaluates original normalized monomials."""
    e=level(n,p)
    mod=p**k
    D=fmpz_poly.cyclotomic(d)
    F=nmod_poly(list(map(int,D.coeffs())),mod)
    # Sparse exponent fold modulo X^d-1, then reduce by the monic Phi_d.
    step=p**max(0,e-k+1)
    L=[0]*d
    L[0]=p**e%mod
    for j in range(step,n+1,step):
        a,u=peel(j,p)
        L[j%d]=(L[j%d]+p**(e-a)*pow(u,-1,mod))%mod
    return nmod_poly(L,mod)%F,D


def top_gcd(m,p,e):
    b=m//p**e
    H=nmod_poly([0]+[pow(i,-1,p) for i in range(1,b+1)],p)
    X=nmod_poly([0,1],p)
    if H.degree() <= 1:
        return nmod_poly([1],p)
    Z=H.gcd(X.pow_mod(m,H)-1)
    return Z//Z.gcd(X-1)


def rational_center(m,p,k):
    g,_=precision_poly(m,p,k,1)
    return int(g[0])-p**level(m,p)


def strict_q3(n):
    K=n.bit_length()-1
    return 3*2**K<=2*n and 4*n<7*2**K


def main():
    count=0
    for p,hi in [(3,27),(5,9),(7,5)]:
        for m in range(1,hi+1,2):
            if m%p==0:
                continue
            e=level(m,p)
            if top_gcd(m,p,e).degree()!=0 or rational_center(m,p,e+1)%p**(e+1)==0:
                continue
            # e=0 admits no nontrivial v<=e-1 centre by the stated test.
            if m>1 and e==0:
                continue
            assert local_exact(m,p)==local_exact(m*p*p,p)
            count+=1
    assert local_exact(3,5)==(0,-1) and local_exact(75,5)==(0,1)

    p,m,e=11,13689,3
    assert top_gcd(m,p,e)==nmod_poly([1,1,1],p)
    assert rational_center(m,p,e+1)%p**(e+1)==7502
    mixed=0
    for k in range(4):
        n=m*p**k
        for j in range(k+1):
            d=3*p**j
            G,D=precision_poly(n,p,2,d)
            assert all(int(c)%p==0 for c in G.coeffs())
            U=nmod_poly([int(c)//p for c in G.coeffs()],p)
            W=nmod_poly(list(map(int,D.coeffs())),p)
            copies=1 if j==0 else (p-1)*p**(j-1)
            assert int(W.resultant(U))==pow(2,copies,p)
            mixed+=1
        for j in range(1,k+1):
            G,D=precision_poly(n,p,3,p**j)
            assert all(int(c)%121==0 for c in G.coeffs())
            U=nmod_poly([int(c)//121 for c in G.coeffs()],p)
            assert U==nmod_poly([7],p)
    # Three seeds and explicit returned strict-Q3 exponents. These computations
    # use only finitely many cells; the inflation proof covers all heights.
    epochs=[]
    for m,p,c,N in [(13689,11,1,2),(824651058609,97,18,35),(6597320675625,137,4,60)]:
        e=level(m,p)
        assert top_gcd(m,p,e)==nmod_poly([1,c,1],p)
        depth=3 if p==11 else 2
        assert rational_center(m,p,depth)%p**depth!=0
        assert char(N*pow((4-c*c)%p,-1,p),p)==-1
        js=[h for h in range(1,201) if strict_q3(m*p**(2*h))]
        assert js
        epochs.append((m,p,len(js),js[0]))
    rectangle=0
    for h in (0,1,2,5):
        for e in range(2,61):
            a,b=1244*11**(e-2),1245*11**(e-2)
            K=(a*11**(2*h)).bit_length()-1
            if not (3*2**K<=2*a*11**(2*h) and 4*b*11**(2*h)<=7*2**K):
                continue
            s=isqrt(a-1)+1
            s+=(117-s)%1320
            m=s*s
            if m>=b:
                continue
            assert strict_q3(m*11**(2*h)) and rational_center(m,11,3)%1331==847
            assert top_gcd(m,11,e)==nmod_poly([1,1,1],11)
            G,D=precision_poly(m,11,2,3)
            assert all(int(c)%11==0 for c in G.coeffs())
            assert int(nmod_poly(list(map(int,D.coeffs())),11).resultant(
                nmod_poly([int(c)//11 for c in G.coeffs()],11)))==2
            rectangle+=1
    assert rectangle
    print("full exact rational inflation comparisons / mixed lift checks / Q3 towers / two-parameter controls",
          count,mixed,epochs,rectangle)


if __name__=="__main__":
    main()
