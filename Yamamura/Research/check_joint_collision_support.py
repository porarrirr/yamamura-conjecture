"""Exact relative norms modulo the lower norm; no integer or prime scan."""
from argparse import ArgumentParser
from itertools import combinations
from math import gcd, lcm
from time import monotonic

from flint import fmpz, fmpz_poly, nmod_poly
from sympy import isprime, primitive_root


def cyclo_ops(q, k, modulus=None):
    d, h = q**k, q**(k-1)
    phi = fmpz_poly([int(i % h == 0) for i in range(d-h+1)])

    def reduce(x):
        z = [fmpz(0)] * d
        for i,c in enumerate(x):
            z[i%d] += c
        a = [z[i]-z[d-h+i%h] for i in range(d-h)]
        return fmpz_poly([v%modulus for v in a] if modulus is not None else a)

    def twist(x,u):
        z = [fmpz(0)] * d
        for i,c in enumerate(x):
            z[i*u%d] = c
        return reduce(z)

    def product(x,r,u):
        if r==1:
            return x
        v = product(x,r//2,u)
        z = reduce(v*twist(v,pow(u,r//2,d)))
        return reduce(z*twist(x,pow(u,r-1,d))) if r%2 else z

    return phi,reduce,product


def coordinates(P, q, g):
    a,b,c = P[0], P[1], P[g]
    squares = {j*j%q for j in range(1,q)}
    assert all(P[j] == (b if j in squares else c) for j in range(1,q))
    # eta_+=omega-1, eta_-=-omega
    return a-b,b-c


def norm(x, m):
    a,b=x
    return a*(a+b)-m*b*b


def conjugate(x):
    a,b=x
    return a+b,-b


def sum_ideal_index(x,y,m):
    a,b=x
    c,d=y
    vectors=((a,b),(m*b,a+b),(c,d),(m*d,c+d))
    return gcd(*(u*z-v*w for (u,v),(w,z) in combinations(vectors,2)))


def exact(q, check_direct=False):
    assert isprime(q) and q>=3
    start=monotonic()
    n=q*q
    g=int(primitive_root(q))
    h=(q-1)//2
    m=((q if q%4==1 else -q)-1)//4
    L=fmpz(lcm(*range(1,n+1)))
    a=[L+L//n]+[L//j for j in range(1,n)]
    phi1,red1,pr1=cyclo_ops(q,1)
    A1=red1(a)
    alpha=coordinates(pr1(A1,h,g*g%q),q,g)
    U=norm(alpha,m)
    assert U>1 and U%2 and U%q
    if check_direct:
        assert U==phi1.resultant(A1)
    phi2,red2,pr2=cyclo_ops(q,2,U)
    B=pr2(red2(a),q,q+1)
    assert all(not c for i,c in enumerate(B) if i%q)
    phi1m,red1m,pr1m=cyclo_ops(q,1,U)
    beta=coordinates(pr1m(red1m([B[j] for j in range(0,len(B),q)]),h,g*g%q),q,g)
    Vmod=norm(beta,m)%U
    G=U.gcd(Vmod)
    same,opposite=[sum_ideal_index(alpha,v,m) for v in (beta,conjugate(beta))]
    assert gcd(U,same*opposite)%G==0 and G%same==0 and G%opposite==0
    if check_direct:
        T=phi2.resultant(fmpz_poly(a)%phi2)
        assert T%U==Vmod
        for p in (97,101,103):
            to_mod=lambda x:nmod_poly([int(c%p) for c in x],p)
            assert to_mod(phi2).resultant(to_mod(fmpz_poly(a)%phi2))==T%p
    stripped=U//G
    print(q,U.bit_length(),G,same,opposite,not stripped.is_square(),
          f"{monotonic()-start:.2f}s",flush=True)
    return G,same,opposite,not stripped.is_square()


def geometric(x, r, mod):
    if not r:
        return type(x)([1],mod.modulus()),type(x)([],mod.modulus())
    b,t=geometric(x,r//2,mod)
    u=b*b%mod
    v=(1+b)*t%mod
    return (u*x%mod,(u+v)%mod) if r%2 else (u,v)


def band_norms(q,p):
    n=q*q
    P=p
    while P*p<=n:
        P*=p
    b=n//P
    r=pow(b,-1,p)
    K=nmod_poly([b*pow(j,-1,p)%p for j in range(1,b+1)],p)
    X=nmod_poly([0,1],p)
    Z,T=geometric(X,q,K)
    _,U=geometric(Z,q,K)
    return (int(K.resultant(T))*pow(r,q-1,p)%p,
            int(K.resultant(U))*pow(r,n-q,p)%p)


def split_vals(q,p,z):
    # Two-depth grouped harmonic calculation; p>q and p=1 mod q.
    # Exact pF_n values modulo p² at the Teichmüller roots.
    n=q*q
    b,u=divmod(n,p)
    a=[0]*q
    tail=[0]*q
    for j in range(1,p):
        inv=pow(j,-1,p)
        a[j%q]+=inv
        if j<=u:
            tail[(b+j)%q]+=inv
    t=nmod_poly(a,p)*nmod_poly([1]*b,p)
    coef=[p*((int(t[j])+int(t[j+q])+tail[j])%p) for j in range(q)]
    coef[0]+=p
    for j in range(1,b+1):
        coef[j]+=pow(j,-1,p*p)
    w=pow(z,p,p*p)
    assert pow(w,q,p*p)==1
    # Chirp convolution per #664; checked at the two contacts by an
    # independent scalar block calculation below.
    A=[1]*q
    D=[1]*q
    for j in range(1,q):
        A[j]=pow(w,((q+1)//2*j*j)%q,p*p)
        D[j]=pow(A[j],-1,p*p)
    conv=nmod_poly([a*x%(p*p) for a,x in zip(A,coef)],p*p)*nmod_poly(D,p*p)
    return [(int(conv[j])+int(conv[j+q]))*A[j]%(p*p) for j in range(q)]


def scalar_value(n,p,w):
    b,u=divmod(n,p)
    x=w%p
    h=pow(w,p,p*p)
    S=(pow(x,b,p)-1)*pow(x-1,-1,p)%p
    s=t=0
    v=1
    for j in range(1,p):
        v=v*x%p
        r=v*pow(j,-1,p)
        s+=r
        if j<=u:
            t+=r
    return (p+p*(s*S+t*pow(x,b,p))+
            sum(pow(h,j,p*p)*pow(j,-1,p*p) for j in range(1,b+1)))%(p*p)


def actual_two_contacts():
    controls=[
        (3593,7187,4707,955,1322,4877,5195,2007,4929,3191,False,11,8),
        (7129,28517,9056,5365,1540,13442,8113,11705,10275,12686,True,29,18),
        (21569,172553,162015,6160,49084,25797,84388,7981,131356,92761,True,13,8)]
    for q,p,z,j,y,x1,x2,U,V,unit,sq,other_p,other_unit in controls:
        assert isprime(q) and isprime(p) and isprime(other_p)
        n=q*q
        M=1<<(n.bit_length()-1)
        assert 6*M<4*n<7*M and q<p<n and p%q==1 and p%n!=1
        assert z!=1 and pow(z,q,p)==1 and pow(z,j,p)==y
        assert pow(j,(q-1)//2,q)==1
        values=split_vals(q,p,z)
        assert [i for i in range(1,q) if values[i]%p==0]==[1,j]
        assert values[1]==p*x1 and values[j]==p*x2
        for i in (1,j):
            w=pow(z,p*i,p*p)
            assert scalar_value(n,p,w)==values[i]
        L=1
        for value in values[1:]:
            L=L*(value%p or value//p)%p
        assert L==U
        zero,R=band_norms(q,p)
        assert zero==0 and R==V!=0
        assert U*V%p==unit and (pow(unit,(p-1)//2,p)==1)==sq
        if sq:
            assert pow(-x1*x2,(p-1)//2,p)==p-1
            assert pow((1-z)*(1-y),(p-1)//2,p)==1
        u,v=band_norms(q,other_p)
        assert u*v%other_p==other_unit
        assert pow(other_unit,(other_p-1)//2,other_p)==other_p-1
        print(q,p,"same label, depths 1+1, locally square:",sq,
              "; independent unit:",other_p,other_unit,flush=True)


if __name__=="__main__":
    parser=ArgumentParser()
    parser.add_argument("q",type=int,nargs="*",default=[5,7,29,41])
    args=parser.parse_args()
    actual_two_contacts()
    for q in args.q:
        data=exact(q,check_direct=q<=7)
        if q in (5,7,29,41,59):
            assert data==(1,1,1,True)
