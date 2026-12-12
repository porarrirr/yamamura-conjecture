#!/usr/bin/env python3
"""Four exact global collision sign pairs on one fixed support."""
from hashlib import sha256

from math import gcd,isqrt,lcm,prod
from flint import fmpz_mat,fmpz_poly,fmpq_poly,nmod_poly

N=25;L=lcm(*range(1,N+1));WITNESS=4572551
g=fmpz_poly([1]*N);x=fmpz_poly([0,1]);A=fmpz_poly([L]+[L//i for i in range(1,N+1)])
# Signs, shift residue for cleared A, two roots, regular product,
# divided digits for the two p^2 lifts, and normalized full unit.
cases={
  151: {
    (-1,-1):(22656,(124,44),68,(3,126),34),
    (1,1):(22737,(81,98),150,(111,125),17),
    (-1,1):(22688,(125,8),5,(132,132),144)},
  251: {
    (-1,-1):(62980,(123,94),39,(83,174),245),
    (1,-1):(62899,(219,249),185,(37,13),131)}}

def prime(p):
    return p>1 and all(p%i for i in range(2,isqrt(p)+1))

def chi(a,p):
    r=pow(a%p,(p-1)//2,p)
    assert r in (1,p-1)
    return 1 if r==1 else -1

def unit(a,p):
    e=0
    while a%p==0:a//=p;e+=1
    return e,a%p

def local(c,p,expect):
    c0,rr,R,u,ang=cases[p][expect]
    assert c%p**2==c0
    GG=nmod_poly([1]*N,p);XX=nmod_poly([0,1],p)
    f=nmod_poly([int(a)%p for a in (A+c).coeffs()],p)
    H=(XX-rr[0])*(XX-rr[1])
    assert GG.gcd(f)==H and int((GG//H).resultant(f))==R
    got=[]
    for r in rr:
        z=pow(r,p,p*p)
        assert pow(z,N,p*p)==1 and z%p==r
        f1=int((A+c)(r))%p**2;f2=int((A+c)(z))%p**2
        assert f1==f2 and f1%p==0 and f1
        got.append(f1//p)
    assert tuple(got)==u and (u[0]+u[1])%p
    assert R*prod(u)%p==ang and chi(ang,p)==1
    s=chi(-prod(u),p)
    assert (s,s*chi(int(H(1)),p))==expect

def pencil():
    cols=[];S=-A%g
    for _ in range(N-1):
        cols.append([S[j] for j in range(N-1)])
        S=S*x%g
    R=fmpz_mat(list(map(list,zip(*cols)))).charpoly()
    assert A.derivative()==L*g and R[0]==g.resultant(A)
    assert int(R[0].gcd(R[1]))==31
    return R

def crt(base,a,b):
    M=base;a1=0
    for N,r in [(31,1),(151**2,a),(251**2,b)]:
        assert gcd(M,N)==1
        a1+=M*((r-a1)*pow(M,-1,N)%N);M*=N
    return a1

def jets(c,W,e_range):
    # Independent inverse/trace calculation of the exact weighted norm jets.
    S=fmpq_poly((A+c)%g)
    d,b,_=S.xgcd(fmpq_poly(g))
    assert d==1
    q=b*W
    assert all(a.denominator==1 for a in list(q))
    out=[]
    for e in e_range:
        w=q*fmpq_poly(x**e)%fmpq_poly(g)
        t=N*w[0]-w(1)
        # In the reduced power basis the only constant term comes
        # from exponent zero; trace(z^i)=-1 for 0<i<N.
        assert t.denominator==1
        out.append(int(t))
    return out

def main(bits):
    R=pencil()
    Delta=abs(int(R.resultant(R.derivative())))
    assert Delta
    for p in (31,151,251):
        assert prime(p) and Delta%p==0
        while Delta%p==0:Delta//=p
    assert prime(WITNESS) and unit(int(R[0]),WITNESS)[0]==1
    base=lcm(Delta,5,WITNESS**2,2**bits)
    old=tuple(v%(1<<bits) for v in (int(R[0]),*jets(0,int(R[0]),range(6))))
    combinations={
      (1,1):((-1,-1),(-1,-1)),
      (1,-1):((1,1),(1,-1)),
      (-1,1):((-1,-1),(1,-1)),
      (-1,-1):((1,1),(-1,-1))}
    for s,(a,b) in combinations.items():
        assert s==tuple(x*y for x,y in zip(a,b))
        c=crt(base,cases[151][a][0],cases[251][b][0])
        assert c and c%2**bits==0
        local(c,151,a);local(c,251,b)
        W=int(R(c));J0=int(R.derivative()(c))
        assert gcd(W,J0)==151*251
        assert W%(WITNESS**2)==int(R[0])%(WITNESS**2)
        for p,tag in ((151,a),(251,b)):
            assert unit(W,p)==(2,cases[p][tag][-1])
        # The exact global support/content, two depths and square
        # condition do not distinguish any of the four sign pairs.
        assert unit(W,WITNESS)[0]==1
        z=jets(c,W,range(6))
        assert z[0]==J0
        dyadic=tuple(v%(1<<bits) for v in (W,*z))
        assert old==dyadic
        print(s,"content",gcd(W,J0),"local",a,b,"private valuation",WITNESS,
              "c bits",c.bit_length(),"hex digest",sha256(hex(c).encode()).hexdigest(),flush=True)

if __name__=="__main__":
    import sys
    main(int(sys.argv[1]) if len(sys.argv)>1 else 256)
