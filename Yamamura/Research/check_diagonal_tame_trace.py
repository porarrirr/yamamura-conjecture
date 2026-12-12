"""Compress the two diagonal order-three traces at 9*7*m."""
from functools import cache
from math import gcd, lcm
from sys import argv
from time import monotonic
from flint import fmpz, fmpz_poly, fmpq_poly, nmod_poly
from sympy import Matrix, isprime, primitive_root
from check_frobenius_row_cross_cut import N,L,Packet,phi,rel_norm,chart_modulus


@cache
def trace_data(eps):
    """Coordinates in Q(zeta_3, sqrt(-7)) via the Q(zeta_21) power basis."""
    assert eps in [1,2]
    C=fmpq_poly(phi(21))
    w=fmpq_poly([0,1])
    b=w**3; k=w**7
    s=(1+2*(b+b**2+b**4))%C
    assert ((s*s)%C)==fmpq_poly([-7])
    def period(j,l):
        return sum((b**((j*pow(2,t,7))%7))*(k**((l*t)%3)) for t in range(3))%C
    R=period(1,eps)
    g,I,_=R.xgcd(C)
    assert g==fmpq_poly([1]) and R*I%C==g
    basis=[fmpq_poly([1]),k,s,k*s%C]
    def rat(a):
        from sympy import Rational
        return Rational(int(a.numerator),int(a.denominator))
    M=Matrix(12,4,lambda i,j:rat(basis[j][i]))
    chosen=list(M.T.rref()[1])
    assert len(chosen)==4
    A=M[chosen,:].inv()
    def coords(p):
        t=A*Matrix([rat(p[j]) for j in chosen])
        U=fmpq_poly([0])
        from flint import fmpq
        for a,x in zip(t,basis):U+=fmpq(int(a.p),int(a.q))*x
        assert U==p
        return list(t)
    u={(j,l):coords(period(j,eps*l)*I**l%C) for j in range(7) for l in range(3)}
    v=coords(k*R**3%C)
    D=lcm(*(int(z.q) for c in u.values() for z in c))
    E=lcm(*(int(z.q) for z in v))
    u={i:[int(a*D) for a in v0] for i,v0 in u.items()}
    v=[int(a*E) for a in v]
    return D,E,u,v


def diagonal(n,m,eps,Q):
    """If the diagonal trace vanishes at a place above p, p divides this norm."""
    assert n%(63*m)==0 and gcd(m,21)==1
    D,E,coeff,cube=trace_data(eps)
    assert Q.gcd(D*E)==1
    d0=3*m
    R=Packet(d0,Q)
    rows=[[[fmpz(0)]*d0 for _ in range(2)] for _ in range(3)]
    den=L(n)
    rows[0][0][0]=3*D*den
    for j in range(1,n+1):
        deg=(3*j+m*(j//3))%d0
        ell=j%3
        u=den//j
        c=coeff[j%7,ell]
        for k,a in enumerate(c):
            if a:
                rows[ell][k//2][(deg+(k%2)*m)%d0]+=a*u
    a,b,c=[tuple(R.rem(fmpz_poly(w)) for w in P) for P in rows]
    vals=[]
    for k in range(2):
        U=[0]*d0;U[0]=cube[2*k];U[m]=cube[2*k+1]
        vals.append(R.rem(fmpz_poly(U)))
    C=tuple(vals)
    def mul(U,V):
        a,b=U;x,y=V
        return R.rem(R.mul(a,x)-7*R.mul(b,y)),R.rem(R.mul(a,y)+R.mul(b,x))
    def add(U,V):
        return tuple(R.rem(u+v) for u,v in zip(U,V))
    def mulZ(n,U):
        return tuple(R.rem(n*u) for u in U)
    def cube3(x):
        return mul(mul(x,x),x)
    # C/E = theta^3. Scale the relative cubic norm by E^2.
    out=mulZ(E*E,cube3(a))
    out=add(out,mulZ(E,mul(C,cube3(b))))
    out=add(out,mul(mul(C,C),cube3(c)))
    out=add(out,mulZ(-3*E,mul(C,mul(mul(a,b),c))))
    U,V=out
    return rel_norm(d0,R.rem(R.mul(U,U)+7*R.mul(V,V)),Q)


def controls():
    tests=0
    for m in (1,5,11):
        n=63*m
        for k in (2,4,6,8,10,12,20):
            p=k*n+1
            if not isprime(p):continue
            root=pow(int(primitive_root(p)),k,p)
            for eps in (1,2):
                D,E,*_=trace_data(eps)
                den=int(L(n)%p)
                g=next(x for x in range(1,n) if x%9==4 and x%7==pow(2,eps,7) and x%m==1%m)
                assert pow(g,3,n)==1 and g!=1
                A=nmod_poly([1]+[pow(j,-1,p) for j in range(1,n+1)],p)
                # Product over one representative per exponent-orbit.
                seen=set();N0=1
                for j in range(1,n):
                    if gcd(j,n)!=1 or j in seen:continue
                    orbit={j,j*g%n,j*g*g%n}
                    assert len(orbit)==3
                    seen.update(orbit)
                    t=sum(int(A(pow(root,i,p))) for i in orbit)
                    N0=N0*(t*D*den)%p
                # The inner norm was scaled by E^2; the base degree is 4*phi(m).
                from sympy import totient
                N0=N0*pow(E,8*int(totient(m)),p)%p
                assert diagonal(n,m,eps,fmpz(p))==N0, (m,p,eps)
                tests+=1
    print("direct diagonal orbit norms",tests,flush=True)


if __name__=="__main__":
    controls()
    if "--actual" in argv:
        Q=chart_modulus()
        for eps in (1,2):
            t=monotonic()
            s=diagonal(N,121,eps,Q)
            print("actual diagonal 7623",eps,"gcd bits",Q.gcd(s).bit_length(),"seconds",round(monotonic()-t,2),flush=True)
