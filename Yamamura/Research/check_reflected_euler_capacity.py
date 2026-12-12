#!/usr/bin/env python3
"""Replay the mixed-conductor Euler cut without polynomial factor searches."""
from functools import reduce
from math import gcd, prod
from time import monotonic

from flint import nmod_poly
from sympy import factorint, isprime, n_order, primerange


def ngcd(a,b):
    return a.gcd(b)


def monic(P,p):
    return P*pow(int(P.leading_coefficient()),-1,p) if P else P


def radical_degree(P):
    return (P//P.gcd(P.derivative())).degree()


def reverse(P,p):
    return nmod_poly(list(P.coeffs())[::-1],p)


def group_data(b,p,M,reflected):
    """Returns rows as (first index, last index, length, offset set)."""
    v,s=divmod(b,M)
    for a,z,w in ((1,s,v+1),(s+1,M,v)):
        if a>z or w==0:
            continue
        C=set(range(a,z+1))
        if reflected:
            C |= {p-M*(w-1)-c for c in C}
        assert all(0<c and c+M*(w-1)<p for c in C)
        yield a,z,w,sorted(C)


def small_rows(b,p,M):
    return [nmod_poly([pow(k,-1,p) for k in range(h,b+1,M)],p)
            for h in range(1,M+1) if h<=b]


def integrate(p,M,columns,indices,constant=False):
    if constant:
        c0=pow(prod(c for c in columns if c)%p,-1,p)
        coefficients=[c0]
    else:
        coefficients=[]
    coefficients.extend(pow(prod((M*j+c)%p for c in columns)%p,-1,p)
                        for j in indices)
    return nmod_poly(coefficients,p)


def operate(P,p,M,columns):
    return nmod_poly([int(a)*prod((M*j+c)%p for c in columns)%p
                      for j,a in enumerate(P.coeffs())],p)


def euler_gcd(P,p,count):
    x=nmod_poly([0,1],p)
    D=P
    g=monic(P,p)
    for _ in range(1,count):
        D=x*D.derivative()
        g=g.gcd(D)
    return g


def lower_control(b,p,M,reflected):
    x=nmod_poly([0,1],p)
    direct=small_rows(b,p,M)
    if reflected:
        direct += [reverse(P,p) for P in direct]
    Q=monic(reduce(ngcd,direct),p)
    integrated=[]
    for a,z,w,C in group_data(b,p,M,reflected):
        exact=[nmod_poly([pow(h+M*j,-1,p) for j in range(w)],p) for h in C]
        I=integrate(p,M,C,range(w))
        assert I.degree()==w-1
        for j,h in enumerate(C):
            assert operate(I,p,M,[c for c in C if c!=h])==exact[j]
        E=euler_gcd(I,p,len(C))
        assert E==monic(reduce(ngcd,exact),p)
        integrated.append(E)
    # No spurious zero coordinate: every ordinary row has nonzero constant.
    E=monic(reduce(ngcd,integrated),p)
    assert E==Q
    assert all(radical_degree(Q)*len(C)<=w-1 for _,_,w,C in group_data(b,p,M,reflected))
    return Q


def upper_rows(n,p,M):
    v=n//M
    for h in range(1,M+1):
        yield nmod_poly([int(h==M)]+[pow(M*j+h-M,-1,p) for j in range(1,v+1)],p)


def upper_control(n,p,M,reflected):
    x=nmod_poly([0,1],p)
    v=n//M
    torsion=nmod_poly([1]*v,p)  # y^v=1, y!=1
    rows=list(upper_rows(n,p,M))
    if reflected:
        rows += [reverse(R,p) for R in rows]
    g=reduce(ngcd,rows,torsion)
    if reflected and p-n<M:
        assert g.degree()==0
        return g
    C=list(range(1-M,1))
    if reflected:
        C+=list(range(p-n-M+1,p-n))
    assert len({c%p for c in C})==len(C)
    I=integrate(p,M,C,range(1,v+1),constant=True)
    for h in C:
        a=[int(h==0)]+[pow(M*j+h,-1,p) for j in range(1,v+1)]
        assert operate(I,p,M,[c for c in C if c!=h])==nmod_poly(a,p)
    assert operate(I,p,M,C)==torsion*x
    E=euler_gcd(I,p,len(C)+1).gcd(torsion)
    # Reflection of the constant-bearing row is an additional test;
    # the integrated homogeneous reflected rows give a necessary parent gcd.
    if reflected:
        assert E.gcd(reverse(rows[M-1],p))==g
    else:
        assert E==g
    assert E.degree()*(len(C)+1)<=I.degree()
    if reflected:
        revI=reverse(I,p)
        Z=I+x*revI
        assert M*x*Z.derivative()==(n+M)*x*revI
        assert (n+M)%p
        EZ=euler_gcd(Z,p,len(C)+2).gcd(torsion)
        assert not (EZ % g)
        assert g.degree()*(2*M+1)<=v+1
    return g


def top_kernel(d,p):
    f=int(n_order(p%d,d))
    D, M=d,1
    for q in factorint(d):
        while D%(q*q)==0 and f == q*M*int(n_order(p%(D//q),D//q)):
            D//=q
            M*=q
    assert M==f//int(n_order(p%D,D)) and f%M==0
    return f,M


def leading(n,p):
    while n>=p:
        n//=p
    return n


def radical_core(n,p):
    while n%p==0:
        n//=p
    return n


def odd_contact_requirement(d,p,reciprocal):
    """Distinct y roots from one orbit and, if needed, its inverse."""
    f,M=top_kernel(d,p)
    return f,M,(f//M)*(1+int(reciprocal and not (f%2==0 and pow(p,f//2,d)==d-1)))


def capacity(b,p,M,reflected):
    v=b//M
    if not v:
        return 0
    return min((w-1)//len(C) for _,_,w,C in group_data(b,p,M,reflected))


def full_stationary(n,p,above):
    if above:
        return nmod_poly([1]+[pow(j,-1,p) for j in range(1,n+1)],p)
    return nmod_poly([0]+[pow(j,-1,p) for j in range(1,leading(n,p)+1)],p)


def primitive_gcd(n,d,p,above,reflected):
    x=nmod_poly([0,1],p)
    H=full_stationary(n,p,above)
    g=H.gcd(x.pow_mod(d,H)-1)
    for q in factorint(d):
        g=g//g.gcd(x.pow_mod(d//q,g)-1) if g.degree() else g
    return g.gcd(reverse(H,p)) if reflected else g


def direct_fibre_check(n,p,M,reflected):
    from sympy import primitive_root
    m=radical_core(n,p)
    assert m%M==0 and (p-1)%M==0
    x=nmod_poly([0,1],p)
    H=full_stationary(n,p,p>n)
    T=x**m-1
    w=pow(int(primitive_root(p)),(p-1)//M,p)
    for i in range(M):
        R=H.compose(x*pow(w,i,p))
        T=T.gcd(R)
        if reflected:
            T=T.gcd(reverse(R,p))
    if p>n:
        # y=1 excluded by upper_control, so remove the entire y=1 fibre.
        T=T//T.gcd(x**M-1)
        C=upper_control(n,p,M,reflected)
    else:
        C=lower_control(leading(n,p),p,M,reflected).gcd(x**(m//M)-1)
    assert C.compose(x**M)==T


def strict_q3(n):
    a=1<<(n.bit_length()-1)
    return 6*a<=4*n<7*a


def examples():
    below=((441,63,29,False), (3249,9,281,False),
           (13225,575,229,True), (441,9,23,True))
    for n,d,p,refl in below:
        assert strict_q3(n) and n%d==0 and isprime(p)
        b=leading(n,p)
        f,M,R=odd_contact_requirement(d,p,refl)
        assert f+(M*M+1)//2<=b and f*(M+1)<=n
        assert capacity(b,p,M,refl)<R
        if refl:
            assert R<=capacity(b,p,M,False)
        assert primitive_gcd(n,d,p,False,refl).degree()==0
        print("strict lower cut:", n,d,p,b,f,M,R,capacity(b,p,M,refl))
    for n,p,M,ds,refl in ((441,43,3,(9,63),False),(3249,113,3,(9,171),True)):
        assert strict_q3(n) and isprime(p)
        b=leading(n,p)
        req=[]
        for d in ds:
            f,G,Rmax=odd_contact_requirement(d,p,refl)
            assert G%M==0 and n%d==0
            req.append(Rmax*(G//M))
        cap=capacity(b,p,M,refl)
        assert max(req)<=cap<sum(req)
        Q=lower_control(b,p,M,refl)
        assert radical_degree(Q)<=cap
        print("strict pooled cut:", n,p,ds,req,cap,"actual compressed radical degree",radical_degree(Q))
    for n,d,p in ((441,49,443),(3249,3249,3257),(441,441,457),(441,441,487),(12321,12321,12401),(14161,14161,14633)):
        assert strict_q3(n) and n%d==0 and isprime(p) and p>n
        f,M,R=odd_contact_requirement(d,p,True)
        v=n//M
        assert (M+1)*R<=v  # previous multiplicity bound does not exclude the pair
        assert p-n<M or v+1<(2*M+1)*R
        if n==14161:
            assert (2*M-1)*R<=v-1 and 2*M*R<=v
            assert M*R<=p-n and 3*M*R<=n+1
        assert primitive_gcd(n,d,p,True,True).degree()==0
        assert upper_control(n,p,M,True).degree()<R
        print("strict above-degree cut:", n,d,p,f,M,R,v,"gap",p-n)


if __name__=="__main__":
    start=monotonic()
    lower=upper=near=direct=0
    for p in primerange(7,39):
        for M in (1,3,5,7):
            if M>=p:
                continue
            for b in range(1,p):
                lower_control(b,p,M,False)
                lower_control(b,p,M,True)
                lower+=2
            for n in range(M,p,2*M):
                upper_control(n,p,M,False)
                upper_control(n,p,M,True)
                upper+=2
                near+=int(p-n<M)
    for n in (21,25,45,63,81,105,225,441):
        for p in primerange(11,179):
            m=radical_core(n,p)
            for M in (3,5,7):
                if m%M or (p-1)%M:
                    continue
                for ref in (False,True):
                    direct_fibre_check(n,p,M,ref)
                    direct+=1
    examples()
    # A genuine full-fibre zero for a harmonic row, not a Yamamura degree:
    # y=103 has even order in F_179. The reciprocal is not another contact.
    Q=lower_control(154,179,3,False)
    assert Q==nmod_poly([76,1],179) and int(n_order(103,179))==178
    assert lower_control(154,179,3,True).degree()==0
    print(f"{lower} exact lower row tests; {upper} upper tests ({near} near-gap); "
          f"{direct} full fibre replays; time {monotonic()-start:.2f}s")
