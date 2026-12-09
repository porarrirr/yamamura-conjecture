#!/usr/bin/env python3
"""Exact actual harmonic trace jets at unit and nonunit derivative scalars."""
from flint import fmpz_mod_poly_ctx, nmod_poly


def coeffs(n,p,k):
    modulus=p**k
    M=1
    while M*p<=n:M*=p
    A=[M%modulus]
    for i in range(1,n+1):
        c,t=M,i
        while t%p==0:c//=p;t//=p
        A.append(c*pow(t,-1,modulus)%modulus)
    return A


def trace_jet(A,C,phi=None):
    m=(len(A))//2
    A=A+[0]
    y=C([0,1])
    def red(x):
        return x if phi is None else x%phi
    P=C([2*A[m]])
    D=C([0])
    t0,t1=C([2]),y
    u0,u1=C([0]),C([1])
    for k in range(1,m+1):
        P=red(P+(A[m-k]+A[m+k])*t1)
        D=red(D+(A[m-k]-A[m+k])*u1)
        t0,t1=t1,red(y*t1-t0)
        u0,u1=u1,red(y*u1-u0)
    return P,D


def direct_polynomial(n,p):
    C=fmpz_mod_poly_ctx(p)
    x=C([0,1]);a=coeffs(n,p,1);m=(n+1)//2
    P,D=trace_jet(a,C)
    assert P.derivative()==m*D
    Q=C([1])
    t0,t1=C([2]),x
    for _ in range(1,m):
        Q+=t1
        t0,t1=t1,x*t1-t0
    S=P**2-(x**2-4)*D**2
    assert S.derivative()==4*a[0]*D*Q
    psi=C([1]*n)
    xinv=C([-1]*(n-1))
    y=(x+xinv)%psi
    u=(x-xinv)%psi
    z=P.compose_mod(y,psi)
    w=u*D.compose_mod(y,psi)%psi
    A=C(a)%psi
    B=C([0]+list(reversed(a)))%psi
    xm=x**m%psi
    assert ((z-w)*xm-2*A)%psi==0 and ((z+w)*xm-2*B)%psi==0
    assert (P.compose_mod(y,psi)*(x**m%psi)-A-B)%psi==0
    if p>n:
        g=psi.gcd(A).gcd(B)
        if n==21 and p==41:
            assert g==C([1,11,1])
            t=C([11,1])
            assert P%t==D%t==D.derivative()%t==0
            assert D.derivative().derivative()%t!=0
            assert S%(t**4)==0 and S%(t**5)!=0
        return g.degree()
    return None


def depth(v,p,k):
    c=[int(z) for z in v.coeffs() if int(z)]
    if not c:return k
    return min(next(j for j in range(k) if z%p**(j+1)) for z in c)


def composite_inert():
    n,p,k=13689,11,3
    a=coeffs(n,p,k); C=fmpz_mod_poly_ctx(p**k)
    values=[]
    for trace_coeffs in ([1,1],[1,-3,0,1]):
        phi=C(trace_coeffs)
        assert nmod_poly(trace_coeffs,p).factor()[1] == [(nmod_poly(trace_coeffs,p),1)]
        P,D=trace_jet(a,C,phi)
        values.append((phi.degree(), min(depth(P,p,k),depth(D,p,k))))
    assert values==[(1,1),(3,0)]
    assert sum(f*d for f,d in values)==1
    print("actual n=13689, p=11: inert paired trace content depth 1",flush=True)


if __name__=="__main__":
    for n,p in [(9,5),(21,41),(25,13),(29,3),(39,5),(49,5),(57,11),(63,11),(117,11),(125,19)]:
        a=coeffs(n,p,1)
        C=fmpz_mod_poly_ctx(p)
        P,D=trace_jet(a,C)
        if (n,p) in [(29,3),(39,5)]:
            assert P.derivative().is_zero() and not D.is_zero()
        direct_polynomial(n,p)
    composite_inert()
