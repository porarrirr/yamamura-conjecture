"""Exact safe-edge factor signs, root-complement norms and block lifts."""
from argparse import ArgumentParser
from collections import Counter
from math import isqrt, prod
from time import monotonic
import resource

import sympy as sp

X = sp.Symbol("X")


def prime(n):
    return n >= 2 and all(n % i for i in range(2, isqrt(n)+1))


def q3(n):
    N = 1 << (n.bit_length()-1)
    return 6*N <= 4*n < 7*N


def chi(x,p):
    z = pow(x % p,(p-1)//2,p)
    assert z in (0,1,p-1)
    return -1 if z==p-1 else z


def polynomial(p,b):
    return sp.Poly.from_list([b*pow(j,-1,p)%p for j in range(b,0,-1)],X,modulus=p)


def geometric(H,Y,n):
    p=int(H.get_modulus())
    A,S=sp.Poly(1,X,modulus=p),sp.Poly(0,X,modulus=p)
    for bit in bin(n)[2:]:
        S,A=((1+A)*S).rem(H),(A*A).rem(H)
        if bit=="1":
            S,A=(S+A).rem(H),(A*Y).rem(H)
    return A,S


class Quad:
    """(Z/M)[X]/(X^2−TX+N), equally valid for prime powers."""
    def __init__(self,M,T,N):
        self.M,self.T,self.N=M,T%M,N%M

    def k(self,a):
        return (a%self.M,0)

    def add(self,u,v):
        return ((u[0]+v[0])%self.M,(u[1]+v[1])%self.M)

    def scl(self,u,a):
        return (u[0]*a%self.M,u[1]*a%self.M)

    def mul(self,u,v):
        a,b=u;c,d=v
        return ((a*c-self.N*b*d)%self.M,(a*d+b*c+self.T*b*d)%self.M)

    def power(self,u,e):
        A=(1,0)
        while e:
            if e&1:
                A=self.mul(A,u)
            e>>=1
            u=self.mul(u,u)
        return A

    def norm(self,u):
        a,b=u
        return (a*a+self.T*a*b+self.N*b*b)%self.M

    def inverse(self,u):
        d=pow(self.norm(u),-1,self.M)
        return self.scl((u[0]+self.T*u[1],-u[1]),d)

    def geom(self,u,n):
        A,S=self.k(1),self.k(0)
        for bit in bin(n)[2:]:
            S,A=self.mul(self.add(self.k(1),A),S),self.mul(A,A)
            if bit=="1":
                S,A=self.add(S,A),self.mul(A,u)
        return S


def quadratic_control(q,p,T,N):
    R=Quad(p,T,N)
    a=(0,1)
    N%=p; T%=p
    D=(1-T+N)%p
    s=1 if p==2*q+1 else -1
    ch=chi(N,p)
    delta,zeta=R.power(a,q),R.power(a,(p*p-1)//4)
    A=R.norm(R.geom(a,q))
    J=R.norm(R.geom(a,q*q))
    B=R.norm(R.geom(delta,q))
    Y=R.mul(zeta,R.inverse(delta) if s==1 else delta)
    assert Y==R.power(a,q*q) and J==A*B%p
    if ch==1:
        assert chi(B,p)==1
        if A==0:
            assert s==-1 and delta==(1,0) and J==0 and B==q*q%p
        elif s==1:
            assert zeta[1]==0 and zeta[0] in (1,p-1)
            a_sign=(1 if zeta[0]==1 else -1)*chi(D,p)
            assert chi(A,p)==chi(J,p)==a_sign
        else:
            assert chi(A,p)==chi(J,p)==chi(D,p)
    elif s==1:
        assert A and T and J*D%p==(-T*pow(N,(p-3)//4,p))%p
        db=(T%p,-1%p)
        da=R.add(a,R.scl(db,-1))
        ratio=R.mul(R.scl(zeta,-T),R.inverse(da))
        assert ratio==(B,0)
    else:
        assert A*D%p==(1-N)%p and J*D%p==(1+N)%p
        assert B*(1-N)%p==(1+N)%p
    return A,J,B


def linear_control(q,p,a):
    R=Quad(p,0,0)
    u=R.k(a)
    A,J,B=[R.geom(u,q)[0], R.geom(u,q*q)[0], R.geom(R.power(u,q),q)[0]]
    assert J==A*B%p
    if p==2*q+1:
        assert B==(q%p if chi(a,p)==1 else 1)
        if a!=1 and chi(a,p)==1:
            assert A==J==0
        elif a!=1:
            assert A==J==(-2*pow(a-1,-1,p))%p
    else:
        assert J==(q*q%p if a==1 else 1)
    return A,J,B


def logsum(R,x,L,j=1):
    a,v=R.k(1),R.k(0)
    for z in range(1,L+1):
        a=R.mul(a,x)
        v=R.add(v,R.scl(a,pow(pow(z,-1,R.M),j,R.M)))
    return v


def blocks(R,u,n,p,k):
    b,r=divmod(n,p)
    y=R.power(u,p)
    A=R.add(R.k(p),logsum(R,y,b))
    Y=R.power(y,b)
    for h in range(k-1):
        m,v=R.k(0),R.k(1)
        for j in range(b):
            m=R.add(m,R.scl(v,j**h))
            v=R.mul(v,y)
        corr=R.add(R.mul(m,logsum(R,u,p-1,h+1)),
            R.scl(R.mul(Y,logsum(R,u,r,h+1)),b**h))
        A=R.add(A,R.scl(corr,p*(-p)**h))
    return A


def direct(R,u,n,p):
    A,v=R.k(p),R.k(1)
    for j in range(1,n+1):
        v=R.mul(v,u)
        c=pow(j//p,-1,R.M) if j%p==0 else p*pow(j,-1,R.M)
        A=R.add(A,R.scl(v,c))
    return A


def reduced_complement(q,p,Z,H):
    m=q*q
    d=m-1-Z.degree()
    Hp=H*Z
    R=geometric(Hp,sp.Poly(X,X,modulus=p),m)[1].exquo(Z)
    c=int(H.resultant(R))%p
    # Product of omitted n-th roots, using the constant coefficient of Z.
    prodomit=(-1)**Z.degree()*int(Z.TC())%p
    return c*pow(-1,H.degree()*d,p)*pow(H.degree()+1,-d,p)*pow(prodomit,-1,p)%p


def full_plus(q,p):
    assert prime(q) and prime(p) and p==2*q+1 and q3(q*q)
    H=polynomial(p,(q-1)//2)
    P=sp.Poly(X,X,modulus=p)
    Z=H.gcd(geometric(H,P,q)[1])
    rs=[]
    for f,_ in Z.factor_list()[1]:
        assert f.degree()==1
        rs.append(-int(f.TC())%p)
    unit=reduced_complement(q,p,Z,H)
    vals=[]
    for r in rs:
        k=3
        R=Quad(p**k,0,0)
        u=R.k(pow(r,p**(k-1),p**k))
        assert R.power(u,q)==R.k(1)
        A=blocks(R,u,q*q,p,k)
        assert A==direct(R,u,q*q,p)
        a=A[0]
        lead=logsum(R,u,(q-1)//2)[0]
        L=logsum(R,R.k(r),p-1)[0]%p
        S=R.geom(R.k(r),(q-1)//2)[0]%p
        assert lead%p==0 and a%p==0
        assert (a//p)%p==(5+(lead//p)+S*L)%p
        assert a
        v=0
        while a%p==0:
            a//=p
            v+=1
        vals.append((r,v,a%p))
        unit=unit*a%p
    # v_p disc = 1−n+sum(v_i); n square supplies no p factor here.
    val=1-q*q+sum(v for _,v,_ in vals)
    return vals,val,unit


def controls(cap):
    cnt=Counter()
    cut=None
    for q in sp.primerange(3,cap+1):
        for p in (2*q-1,2*q+1):
            if not prime(p):
                continue
            for a in range(1,p):
                linear_control(q,p,a)
                cnt["linear"]+=1
            for T in range(p):
                for N in range(1,p):
                    if chi(T*T-4*N,p)!=-1:
                        continue
                    A,J,B=quadratic_control(q,p,T,N)
                    cnt["quadratic"]+=1
                    if not A:
                        cnt["quadratic lower zeros"]+=1
                        if cut is None and p==2*q-1:
                            cut=q,p,T,N
    return cnt,cut


def cubic_limit():
    q,p=113,227
    f=sp.Poly(X**3+15*X**2-46*X-73,X,modulus=p)
    assert not any(f.eval(r) % p == 0 for r in range(p))
    assert polynomial(p,(q-1)//2).rem(f).is_zero
    d=geometric(f,sp.Poly(X,X,modulus=p),q)[0]
    B=int(f.resultant(geometric(f,d,q)[1])) % p
    assert B==199 and chi(73,p)==1 and chi(B,p)==-1
    return q,p,str(f.as_expr()),73,B


def main(cap):
    t=monotonic()
    cnt,cut=controls(cap)
    print("degree-one/two finite-field controls",cnt,"first synthetic minus singular",cut,flush=True)
    # Compare arbitrary formal elements as well as Teichmüller lifts for both edges.
    lifts=0
    for q,p in ((3,5),(7,13),(11,23),(19,37),(29,59)):
        import itertools
        for T,N in itertools.product(range(1,5),range(1,5)):
            if chi(T*T-4*N,p)!=-1:
                continue
            for k in (2,3,4,5):
                R=Quad(p**k,T,N)
                for u in ((0,1),R.power((0,1),p**(2*(k-1)))):
                    assert blocks(R,u,q*q,p,k)==direct(R,u,q*q,p)
                    lifts+=1
    print("arbitrary/nonsplit multi-digit block checks",lifts,flush=True)
    print("actual cubic square-norm countercontrol",cubic_limit(),flush=True)

    xs=[(29,59),(41,83),(83,167),(113,227),(233,467),(239,479),(641,1283),(653,1307)]
    data=[(q,p,*full_plus(q,p)) for q,p in xs]
    for line in data:
        print("full plus edge",line,flush=True)
    tower = []
    for q,p,vs,_,C in data:
        H = sum(pow(i,-1,p) for i in range(1,(q+1)//2)) % p
        assert H != 0
        new_digits = [((v-1) % p) for _,_,v in vs]
        assert all(new_digits)
        a = next(a for a in range(1,64) if q3((q*p**a)**2))
        tower.append((q,p,H,new_digits,a,(q*p**a)**2))
    assert [row[2] for row in tower] == [35,22,26,78,101,202,568,262]
    print("ramified-tower seed controls and first Q3 return",tower)
    assert [d[-2]%2 for d in data]==[1]*6+[0,0]
    assert data[-1][-1]==377**2%1307==973 and chi(data[-2][-1],1283)==-1
    q,p=653,7
    n=q*q
    assert n//p**6==3 and 2*q-1==3*435
    H=polynomial(p,3)
    r=int(H.resultant(geometric(H,sp.Poly(X,X,modulus=p),n)[1]))%p
    assert r==3 and chi(r,p)==-1
    print("failed edge at 653^2, separate full unit 3 at p=7")
    print(f"{monotonic()-t:.2f} s, {resource.getrusage(resource.RUSAGE_SELF).ru_maxrss} KiB")


if __name__=="__main__":
    parser=ArgumentParser()
    parser.add_argument("--small-prime-cap",type=int,default=37)
    main(parser.parse_args().small_prime_cap)
