"""A small-row norm certificate for large Frobenius fibres."""
from functools import cache
from math import gcd, prod
from sys import argv
from time import monotonic
from flint import fmpz, fmpz_poly, nmod_poly
from sympy import cyclotomic_poly, factorint, isprime, primerange, primitive_root, symbols

N=53361
X=symbols('x')
RESIDUAL=(5929,7623,17787,53361)


@cache
def phi(d):
    return list(reversed(list(map(int,cyclotomic_poly(d,X,polys=True).all_coeffs()))))


@cache
def L(n):
    v=fmpz(1)
    for p in primerange(2,n+1):
        e=p
        while e*p<=n:e*=p
        v*=e
    return v


def original(n,d):
    den=L(n)
    c=[fmpz(0)]*d
    c[0]=den
    for j in range(1,n+1):c[j%d]+=den//j
    return fmpz_poly(c)


def row(n,q,d,j=0):
    assert n%q==0 and 0<=j<q
    m=n//q
    c=[fmpz(0)]*d
    if j==0:
        den=L(m)
        c[0]=q*den
        for k in range(1,m+1):c[k%d]+=den//k
    else:
        from math import lcm
        D=[q*k+j for k in range(m)]
        den=fmpz(lcm(*D))
        for k,s in enumerate(D):c[k%d]+=den//s
    return fmpz_poly(c)


class Packet:
    def __init__(self,d,M):
        self.d=d;self.M=M
        self.fact=factorint(d)
        self.rad=prod(self.fact)
        self.s=d//self.rad
        self.C=fmpz_poly(phi(self.rad))
        self.deg=self.C.degree()*self.s

    def rem(self,A):
        v=A.coeffs()
        if len(v)>self.d:
            for j in range(self.d,len(v)):v[j%self.d]+=v[j]
            del v[self.d:]
        if len(v)>self.deg:
            R=[0]*self.deg
            for j in range(self.s):
                for k,a in enumerate((fmpz_poly(v[j::self.s])%self.C).coeffs()):
                    R[j+k*self.s]=a
            v=R
        if self.M is not None:
            h=self.M//2
            v=[x if -h<=x<=h else (x+h)%self.M-h for x in v]
        return fmpz_poly(v)

    def translate(self,A,g):
        z=[0]*self.d
        for k,v in enumerate(A.coeffs()):
            z[k*g%self.d]=v
        return self.rem(fmpz_poly(z))

    def mul(self,a,b):
        return self.rem(a*b)

    def orbit(self,A,g,k):
        if k==1:return A
        j=k//2; H=self.orbit(A,g,j)
        Z=self.mul(H,self.translate(H,pow(g,j,self.d)))
        return self.mul(Z,self.translate(A,pow(g,k-1,self.d))) if k%2 else Z


def rel_norm(d,A,M=None):
    R=Packet(d,M)
    A=R.rem(A)
    for p,e in R.fact.items():
        if e>1:
            Z=R.orbit(A,1+d//p,p)
            v=Z.coeffs()
            assert all(z==0 for j,z in enumerate(v) if j%p)
            return rel_norm(d//p,fmpz_poly(v[::p]),M)
    for p in R.fact:
        m=d//p
        g=1+m*((int(primitive_root(p))-1)*pow(m,-1,p)%p)
        A=R.orbit(A,g,p-1)
    assert A.degree()<=0
    return A[0] if M is None else A[0]%M


def tame7_norm(n,e,Q):
    """Gaussian-period trace over the order-three seventh-root subgroup."""
    den=L(n)
    a,b=[fmpz(0)]*e,[fmpz(0)]*e
    a[0]=6*den
    marks=[0,1,1,-1,1,-1,-1]
    for j in range(1,n+1):
        u=den//j
        k=j%e
        ch=marks[j%7]
        a[k]+=(-1 if ch else 6)*u
        b[k]+=ch*u
    R=Packet(e,Q)
    u,v=R.rem(fmpz_poly(a)),R.rem(fmpz_poly(b))
    S=R.rem(R.mul(u,u)+7*R.mul(v,v))
    return rel_norm(e,S,Q)


def synthetic_parity_limit(Q):
    # Satisfies the measured low congruences, but the sole unlifted
    # support has even depth. This is not another actual harmonic value.
    a,b=10000610929,10000918621
    w=fmpz(a)**2*b
    assert isprime(a) and isprime(b) and min(a,b)>10**10
    assert a%121==12 and b%N==1 and a%33==b%33==1
    assert w%N==Q%N and w%8==Q%8 and not w.is_square()
    print("synthetic parity limit matches N and 8 residues",flush=True)


def controls():
    # Direct geometric averaging independently compares all lower polynomial
    # rows over completely split fields, including deliberately deformed constants.
    ct=0
    for n,q,d in [(45,3,9),(63,3,63),(99,3,99),(175,5,175),(275,5,275),(363,11,363)]:
        for k in range(2,60,2):
            p=k*n+1
            if not isprime(p):continue
            T=n//q
            z=pow(int(primitive_root(p)),(p-1)//d,p)
            y=pow(z,q,p)
            w=pow(z,d//q,p)
            vals=[]
            for a in range(q):
                x=z*pow(w,a,p)%p
                c=1
                for j in range(n,0,-1):
                    c=(c*x+pow(j,-1,p))%p if j<n else pow(j,-1,p)
                vals.append((c*x+1)%p)
            assert sum(vals)%p==(q+sum(pow(y,k,p)*pow(k,-1,p) for k in range(1,T+1)))%p
            for j in range(1,q):
                lhs=sum(vals[a]*pow(w,(-a*j)%q,p) for a in range(q))%p
                rhs=q*pow(z,j,p)*sum(pow(y,k,p)*pow(q*k+j,-1,p) for k in range(T))%p
                assert lhs==rhs
            ct+=1
    u=0
    for n,q,e in [(45,3,15),(63,3,21),(225,5,45),(363,11,33),(539,7,77),(1089,11,99)]:
        for j in [0,1,q-1]:
            A=row(n,q,e,j);C=fmpz_poly(phi(e))
            W=C.resultant(A)
            assert rel_norm(e,A)==W
            for M in [fmpz(1001),fmpz(65537*65539),fmpz(2**93+1)]:
                assert rel_norm(e,A,M)==W%M
                u+=1
    print("geometric row controls / exact norm controls",ct,u,flush=True)
    gaussian=0
    for e in [3,5,9,11,33]:
        n=e*7
        for k in range(2,18,2):
            p=k*n+1
            if not isprime(p):continue
            g=int(primitive_root(p)); z=pow(g,(p-1)//e,p); w=pow(g,(p-1)//7,p)
            C=[1]+[pow(j,-1,p) for j in range(1,n+1)]
            def val(y):
                t=0
                for a in reversed(C):
                    t=(t*y+a)%p
                return t
            W=1
            den=int(L(n)%p)
            for j in range(1,e):
                if gcd(j,e)!=1:continue
                x=pow(z,j,p)
                a=sum(val(x*pow(w,u,p)%p) for u in (1,2,4))
                b=sum(val(x*pow(w,u,p)%p) for u in (3,5,6))
                W=W*(4*den*den*a*b)%p
            assert tame7_norm(n,e,fmpz(p))==W
            gaussian+=1
    print("direct Gaussian trace-product controls",gaussian,flush=True)


def chart_modulus():
    W=fmpz_poly(phi(33)).resultant(original(N,33))
    assert W.bit_length()==1539471 and W%20857==0
    Q=W//20857
    assert Q%20857 and Q.bit_length()==1539456 and not Q.is_square()
    assert Q%121==23 and Q%33==1
    for p in primerange(2,N+1):
        assert Q%p
    return Q


def test(n,q,d,Q,j=0):
    assert d%q**2==0 and n%d==0
    e=d//q;t=monotonic();A=row(n,q,e,j)
    print("row start n,q,d,j / projection",n,q,d,j,e,flush=True)
    B=rel_norm(e,A,Q)
    G=Q.gcd(B)
    print("row support gcd bits",d,q,j,G.bit_length(),"seconds",round(monotonic()-t,2),flush=True)
    return G


if __name__=="__main__":
    if "--controls" in argv:
        controls()
    pairs=[tuple(map(int,v.split(":"))) for v in argv[1:] if v not in ("--controls","--tame7")]
    if pairs or "--tame7" in argv:
        Q=chart_modulus()
        assert Q%N==24949 and Q%8==5
        assert pow(int(Q),3,49)==22
        synthetic_parity_limit(Q)
        if "--tame7" in argv:
            t=monotonic();g=Q.gcd(tame7_norm(N,1089,Q))
            print("tame Gaussian row d=7623 gcd bits",g.bit_length(),"seconds",round(monotonic()-t,2),flush=True)
        for p,d,*j in pairs:
            test(N,p,d,Q,j[0] if j else 0)
