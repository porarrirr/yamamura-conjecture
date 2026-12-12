#!/usr/bin/env python3
"""Full Hasse aggregate, and separate local angular-square certificate."""
from math import gcd,lcm
from flint import fmpz_mat, fmpq_poly as R
from sympy import isprime,jacobi_symbol
from sympy.ntheory.modular import crt
from check_directional_newton_hasse_jets import Z,hsign,scalar_and_jet,valunit,part


def smith_products(G,A,Wpart,K,B):
    n=G.degree()
    X=Z([0,1])
    cs=[A*X**i%G for i in range(n)]
    S=fmpz_mat([[int(a[j]) for a in cs] for j in range(n)]).snf()
    ds=[1]
    for j in range(n):
        assert S[j,j]
        ds.append(ds[-1]*abs(int(S[j,j])))
    W=int(K[0])
    assert W%Wpart==0 and gcd(W//Wpart,Wpart)==1
    C=[gcd(d,Wpart) for d in reversed(ds)]+[1]
    h=sum(jacobi_symbol(-1,C[j-1]//C[j])==-1 for j in range(1,n+1))
    ell0=W//Wpart
    U=(-1)**(h*(h-1)//2)*int(jacobi_symbol(ell0,Wpart))
    ratio=1
    for j in range(1,n+1):
        m,r=divmod(C[j-1]*C[j+1],C[j]**2)
        assert r==0
        if m==1:
            continue
        P=B(j)
        assert all(int(a)%C[j]==0 for a in P)
        Q=Z([int(a)//C[j] for a in P])
        ell=int(Q[j])
        assert Q.degree()==j and gcd(ell,m)==1
        disc=(-1)**(j*(j-1)//2)*int(Q.resultant(Q.derivative()))//ell
        U*=int(jacobi_symbol(ell0*ell*disc,m))
        ratio*=int(jacobi_symbol(ell*int(Q(1)),m))
    return U,U*ratio


def check_case(G,A,ps):
    K,P=scalar_and_jet(G,A)
    expected=[1,1]
    wpart=1
    details={}
    for p in ps:
        s,_,d,u,_=hsign(K,P,p)
        assert d
        wpart*=p**d
        details[p]=(s,d,u)
        for j in range(2):
            expected[j]*=s[j]
    actual=smith_products(G,A,wpart,K,P)
    assert actual==tuple(expected)
    return actual,details,int(K[0])//wpart


def degree25():
    n=25
    L=lcm(*range(1,n+1))
    G=Z([1]*n)
    A=Z([L]+[L//j for j in range(1,n+1)])
    pair,details,_=check_case(G,A,(11,31,4572551))
    assert pair==(1,1)
    assert details=={11:((-1,-1),1,2),31:((1,-1),2,15),4572551:((-1,1),1,1180190)}
    print("actual degree25, mixed determinant parity",pair,details,flush=True)


def singleton_complement():
    n=25
    L=lcm(*range(1,n+1))
    G=Z([1]*n)
    A=Z([L]+[L//j for j in range(1,n+1)])
    K,_=scalar_and_jet(G,A)
    d=abs(int(K.resultant(K.derivative())))
    while d%31==0:
        d//=31
    modulus=lcm(d,8,5,4572551**2)
    shift=modulus*((124*L)*pow(modulus,-1,31**2)%(31**2))
    X=R([0,1])
    Gq=R(G)
    for change,expected in ((0,(-1,-1)),(shift,(1,1))):
        W=int(K(change))
        J=int(K.derivative()(change))
        g,inv,_=R(A+change).xgcd(Gq)
        assert g==1
        v=(1-X)*inv%Gq
        tr=n*v[0]-v(1)
        k=tr*W
        assert int(k)==k
        B=gcd(W,J)
        for p in (2,5):
            while B%p==0:B//=p
        assert B==31 and part(W,B)==31**2
        V=W//part(W,B)
        assert gcd(V,10)==1
        out=int(jacobi_symbol(J,V)),int(jacobi_symbol(int(k),V))
        assert out==expected
        print("singleton complement",int(change).bit_length(),out,flush=True)


def synthetic(ds,us):
    xs=[2,3,4,7] # product (1-xs) = 36, a rational square
    ps=(11,31)
    mods=[p**5 for p in ps]
    M=mods[0]*mods[1]
    X=Z([0,1])
    G=Z([1])
    for x in xs:
        G*=X-x
    A=Z([])
    for i,x in enumerate(xs):
        vals=[p**ds[j][i]*us[j][i] for j,p in enumerate(ps)]
        val=int(crt(mods,vals)[0])
        Q,R=divmod(G,X-x)
        assert R.is_zero()
        A+=val*pow(int(Q(x)),-1,M)*Q
    A=Z([int(c)%M for c in A])
    return check_case(G,A,ps)


def conic_unit_control():
    B=11*31
    E=(8,B)
    for residues,pattern in (((1,1),(1,1)),((2,3),(-1,-1))):
        u=int(crt((8,11,31),(1,*residues))[0])
        if u==1:
            u+=8*B
        assert gcd(u,B)==1
        witness=any(pow(x,2,B)==u%B for x in range(B))
        chars=tuple(int(jacobi_symbol(u,p)) for p in (11,31))
        assert chars==pattern and witness==(pattern==(1,1))
        z=pow(B,-1,8*u)
        while z in (11,31) or not isprime(z):
            z+=8*u
        assert B*z%(8*u)==1
        assert int(jacobi_symbol(u,z))==1 # both negatives also cancel here
        print("conic compact data",B,u,z,chars,"modular solution",witness,flush=True)


def synthetic_controls():
    pair,rows,c=synthetic(((3,2,0,0),(2,1,0,0)),((2,1,1,1),(1,1,1,1)))
    assert all(row[1]%2 for row in rows.values())
    print("two odd valuation branches",pair,rows,flush=True)
    q=[]
    for us in (((2,1,2,1),(1,1,1,1)),((1,1,2,1),(3,1,1,1))):
        pair,rows,c=synthetic(((1,1,0,0),(1,1,0,0)),us)
        assert pair==(-1,1) and int(jacobi_symbol(c,11*31))==1
        q.append(tuple(int(jacobi_symbol(c,p)) for p in (11,31)))
    assert q==[(1,1),(-1,-1)]
    print("identical two-sign pair and aggregate Jacobi, different angle profiles",q,flush=True)

if __name__=='__main__':
    degree25()
    singleton_complement()
    synthetic_controls()
    conic_unit_control()
