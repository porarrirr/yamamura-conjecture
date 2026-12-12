#!/usr/bin/env python3
"""Replay a strict additional collision constraint from translated Hilbert symbols."""
from math import gcd, lcm, prod
from flint import fmpz_mat, fmpz_poly, nmod_poly
from sympy import isprime, primitive_root


def chi(u, p):
    u %= p
    assert u
    return 1 if pow(u, (p-1)//2, p)==1 else -1


def split_bit(p, d, j, roots, unit):
    """All odd depths are 1 and located at roots. 'unit' strips p where needed."""
    ji=pow(j,-1,d)
    common=sum(pow(x,j,p) in roots for x in roots)
    angle=prod(unit(pow(x,a,p)) for x in roots for a in (j,ji))
    return chi((-1)**common*angle,p)


def dyadic_control(q):
    n=q*q
    M=1<<(n.bit_length()-1)
    L=lcm(*range(1,n+1))
    assert 6*M<4*n<7*M
    c=[0]*n
    for j,a in enumerate([L]+[L//i for i in range(1,n+1)]):
        c[(j-M)%n]=(c[(j-M)%n]+a)%4
    c[0]=(c[0]-1)%4
    assert not any(x%2 for x in c)
    support={i for i,x in enumerate(c) if x}
    expected={M//2,(-M//2)%n}
    if (L//M)%4==3:
        expected.add(0)
    assert support==expected
    # For q² the trace of z^k mod 2 is 1 precisely if q|k but q²∤k.
    # Compare upper/upper, lower/lower, and mixed pairs in the upper field.
    count=0
    for a,b in ((1,1),(1,q),(q,1),(q,q)):
        for r in range(1,n):
            if r%q:
                assert sum(int((a*i+b*r*j)%q==0 and (a*i+b*r*j)%n!=0)
                           for i in support for j in support)%2==0
                count+=1
    return count


def exact_shift():
    n,p,gen,j=25,526651,185088,2
    L=lcm(*range(1,n+1))
    A=fmpz_poly([L]+[L//i for i in range(1,n+1)])
    G=fmpz_poly([1]*n)
    X=fmpz_poly([0,1])
    assert isprime(p) and pow(gen,25,p)==1 and pow(gen,5,p)!=1
    assert A.derivative()==L*G
    cols=[]
    w=-A%G
    for _ in range(n-1):
        cols.append([w[i] for i in range(n-1)])
        w=w*X%G
    D=fmpz_mat(list(map(list,zip(*cols)))).charpoly()
    delta=abs(int(D.resultant(D.derivative())))
    assert delta>0 and delta%p==0
    old_mod=31
    T=delta
    for r in (old_mod,p):
        while T%r==0:
            T//=r
    T=lcm(8,5,T)
    assert gcd(T,old_mod*p)==1
    F31=nmod_poly([int(c) for c in A.coeffs()],old_mod)
    G31=nmod_poly([1]*n,old_mod)
    safe=next(r for r in range(old_mod) if G31.gcd(F31+r).degree()==0)
    a=(-286798+2*p)*pow(T,-1,p*p)%(p*p)
    b=safe*pow(T,-1,old_mod)%old_mod
    C=T*(a+p*p*((b-a)*pow(p*p,-1,old_mod)%old_mod))
    assert C%8==0 and C%5==0 and C%31==safe
    assert (C+286798-2*p)%(p*p)==0
    # Primes not dividing delta cannot have repeated zero eigenvalues in
    # any shifted pencil. All other delta primes are unshifted modulo r;
    # the known unshifted collision content is independently 31.
    assert gcd(int(D[0]),int(D[1]))==31
    pts=(181713,159214)
    assert all(pow(x,25,p)==1 and pow(x,5,p)!=1 for x in pts)
    F=nmod_poly([int(A[0])+C]+[int(c) for c in A.coeffs()[1:]],p)
    S=nmod_poly([1]*n,p)
    t=nmod_poly([0,1],p)
    H=(t-pts[0])*(t-pts[1])
    assert S.gcd(F)==H
    R=int((S//H).resultant(F))
    assert R==295241
    def u(x):
        if x in pts:
            v=(int(A(pow(x,p,p*p)))+C)%(p*p)
            assert v%p==0 and v
            return v//p
        return int(F(x))
    a,b=map(u,pts)
    assert (a,b)==(159929,351792)
    assert chi(R*a*b,p)==1
    assert (chi(-a*b,p),chi(-a*b*int(H(1)),p))==(-1,1)
    assert int(D(C))%(p**3)==p*p*(R*a*b%p)
    assert split_bit(p,25,j,pts,u)==-1
    print("exact shifted degree 25: collision {526651}, square unit",
          R*a*b%p,"old signs (-,+), new upper translate j=2 sign -",flush=True)


def prime_square():
    q,p=7307,102299
    n=q*q
    M=1<<(n.bit_length()-1)
    assert isprime(q) and isprime(p) and 6*M<4*n<7*M and p==14*q+1
    b,r=divmod(n,p)
    inv=[0,1]+[0]*(p-2)
    for j in range(2,p):
        inv[j]=-(p//j)*inv[p%j]%p
    X=nmod_poly([0,1],p)
    K=nmod_poly(inv[1:b+1],p)
    pts=(82597,64415)
    H=(X-pts[0])*(X-pts[1])
    assert K.gcd(X.pow_mod(n,K)-1)==H
    assert all(pow(x,q,p)==1 for x in pts)
    def u(x):
        if x not in pts:
            return x*int(K(x))%p
        z=pow(x,p,p*p)
        through=sum(pow(z,p*j,p*p)*pow(j,-1,p*p) for j in range(1,b+1))
        ell=pow(x,b,p)
        geom=(ell-1)*pow(x-1,-1,p)%p
        full=tail=0
        power=1
        for j in range(1,p):
            power=power*x%p
            full=(full+power*inv[j])%p
            if j<=r:
                tail=full
        v=(p+through+p*(geom*full+ell*tail))%(p*p)
        assert v%p==0 and v
        return v//p
    uv=tuple(map(u,pts))
    assert uv==(93088,33108)
    xh=(X-1)*H
    quotient,rem=divmod(X.pow_mod(n,xh*K)-1,xh)
    assert not rem
    regular=int(K.resultant(quotient))*pow(int(K.leading_coefficient()),
                                           n-3-quotient.degree(),p)*pow(int(H[0]),-1,p)%p
    assert regular==11181 and chi(regular*prod(uv),p)==1
    assert (chi(-prod(uv),p),chi(-prod(uv)*int(H(1)),p))==(-1,1)
    assert pow(pts[0],5515,p)==pts[1]
    assert split_bit(p,q,5515,pts,u)==-1
    # A product of commuting order-2, order-13 and order-281 differences
    # kills every word invariant by a nontrivial Frobenius subgroup.
    g=int(primitive_root(q))
    shifts=[1]
    for r in (2,13,281):
        a=pow(g,(q-1)//r,q)
        assert a!=1 and pow(a,r,q)==1
        shifts += [a*s%q for s in shifts]
    for j in range(1,100):
        row=tuple(split_bit(p,q,j*s%q,pts,u) for s in shifts)
        if prod(row)==-1:
            print("actual 7307² at 102299: j=5515 negative; projected j",j,
                  "shifts",shifts,"signs",row,flush=True)
            return
    raise AssertionError("no projected negative bit")


if __name__=="__main__":
    print("independent dyadic Ramanujan checks:",sum(dyadic_control(q) for q in (5,7,29)))
    exact_shift()
    prime_square()
