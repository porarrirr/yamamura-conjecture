"""A genuine mod-four branch defect invisible to all quadratic characters."""
from itertools import product
from math import gcd, isqrt, lcm

from flint import fmpz_mod_poly_ctx,nmod_poly
from sympy import factorint, n_order, primerange

P,D,N=59,145,1305**2
B,A=8,3


def Q(t):
    return 1<<(t.bit_length()-1)


def expected_values(p,d,a,n):
    m=p*p
    coeffs=[]
    P=p**(a-1)
    for j in range(1,n//P+1):
        c=pow(j//p,-1,m) if j%p==0 else p*pow(j,-1,m)%m
        coeffs.append(c)
    return coeffs,p**a%m


def actual_contact(n,a):
    p,d,b=P,D,B
    assert p%5==4 and p%29==1 and n%d==0 and gcd(p,d)==1
    assert 6*Q(n)<4*n<7*Q(n)
    assert b*p**a<=n<(b+1)*p**a and p**(a+1)>n
    H=nmod_poly([pow(j,-1,p) for j in range(1,b+1)],p)
    X=nmod_poly([0,1],p)
    z=H.gcd(X.pow_mod(d,H)-1)
    rs=[]
    for g,e in z.factor()[1]:
        if X.pow_mod(d,g)!=1:continue
        if any(X.pow_mod(d//r,g)==1 for r in factorint(d)):continue
        rs.append((list(map(int,g)),e))
    assert rs==[([17,20,1],1)]
    H=X*H
    G=H.gcd(X.pow_mod(n,H)-1)
    assert list(map(int,G))==[17,20,1]  # contact on the complete critical grid
    assert pow((20**2-4*17)%p,(p-1)//2,p)==p-1

    m=p*p
    C=fmpz_mod_poly_ctx(m)
    T=C([17,20,1])
    X=C([0,1])
    e=p*pow(p,-1,d)
    z=X.pow_mod(e,T)
    assert z.pow_mod(d,T)==1
    assert [int(z[i])%p for i in range(2)]==[0,1]
    cs,v0=expected_values(p,d,a,n)
    u=z.pow_mod(p**(a-1),T)
    vals=C([v0])
    w=C([1])
    for c in cs:
        w=w*u%T
        vals=(vals+c*w)%T
    vals0=tuple(int(vals[i]) for i in range(2))
    assert all(v%p==0 for v in vals0) and any(vals0)

    # Independent rank-two integer arithmetic, no modular polynomial API
    # for the lift or the descending evaluation.
    def mul(x,y):
        a,b=x;c,d=y
        return ((a*c-17*b*d)%m,(a*d+b*c-20*b*d)%m)
    def power(x,k):
        z=(1,0)
        while k:
            if k&1:z=mul(z,x)
            x=mul(x,x)
            k//=2
        return z
    Y=power((0,1),e)
    assert Y==tuple(int(z[i]) for i in range(2)) and power(Y,d)==(1,0)
    U=power(Y,p**(a-1))
    v=(0,0)
    for c in reversed(cs):
        v=mul(v,U)
        v=((v[0]+c)%m,v[1])
    v=mul(v,U)
    v=((v[0]+v0)%m,v[1])
    assert v==vals0
    print("actual odd-square",n,"conductor",d,"p",p,"selected root",rs[0][0],
          "lift",Y,"normalized digit",tuple(c//p for c in vals0),flush=True)
    # Both routes recover G_0 modulo H, with G_0=G_n/G, without
    # expanding G_n of degree n-1.  Leading factors are retained.
    X=nmod_poly([0,1],p)
    denom=(X-1)*G
    t=X.pow_mod(n,H*denom)-1
    red,rem=divmod(t,denom)
    assert not rem

    def powersum(k,f):
        if not k:return nmod_poly([1],p),nmod_poly([],p)
        u,v=powersum(k//2,f)
        y,u=(v*(1+u))%f,(u*u)%f
        if k%2:return u*X%f,(y+u)%f
        return u,y
    _,r2=powersum(n,H*G)
    red2,rem2=divmod(r2,G)
    assert not rem2 and red==red2

    m0=n-1-G.degree()
    reg=pow(int(H.leading_coefficient()),m0-red.degree(),p)*int(H.resultant(red))%p
    reg=reg*(-1)**(m0*H.degree())%p
    sing=int(G.resultant(nmod_poly([c//p for c in vals0],p)))
    unit=reg*sing%p
    assert unit!=0
    print("complete critical grid valuation=2; regular/singular/full",reg,sing,unit,flush=True)
    return Y,tuple(c//p for c in vals0),unit


def abstract_examples():
    # In (C4 x C4), take the simultaneous generator of order four,
    # whose only involution is global inversion. Individual quadratic
    # characters are trivial on all involutions.
    H={(t%4,t%4) for t in range(4)}
    assert {(a,b) for a,b in H if 2*a%4==2*b%4==0}=={(0,0),(2,2)}
    assert all((2*1*k0+0*k1)%2==0 for k0,k1 in product(range(2),repeat=2))
    assert pow(2,2,5)==4 and pow(2,14,29)==-1%29
    assert pow(2,4,5)==1 and pow(2,7,29)==12
    g=next(x for x in range(1,145) if x%5==2 and x%29==12)
    assert n_order(g,145)==4 and pow(g,2,145)==144
    assert P not in {pow(g,i,145) for i in range(4)}
    # The larger 3-factor optimum from the diagonal construction.
    q=5*13*41
    d=q*q
    assert 6*Q(d)<4*d<7*Q(d)
    assert (int(n_order(7,25)),int(n_order(99,169)),int(n_order(1303,1681)))==(4,4,4)
    f=14683157
    g=23295299
    assert all(x%u for x in (f,g) for u in range(2,isqrt(x)+1))
    assert (f%25,f%169,f%1681)==(7,99,1303)
    assert (g%25,g%169,g%1681)==(24,1,1)
    assert pow(f,2,d)==d-1 and pow(g,2,d)==1
    print("optimal field degrees for d=145 and d=7102225: 4 and 32; mixed involutions rejected",flush=True)


if __name__=="__main__":
    assert actual_contact(N,A)==((1947,1122),(29,50),6)
    assert actual_contact(15532131605**2,11)==((1947,1122),(42,15),46)
    assert pow(6,(P-1)//2,P)==P-1 and pow(46,(P-1)//2,P)==1
    n=15532131605**2; r=47; power=1
    while power*r<=n:power*=r
    assert n%r and n//power==2
    seed=(pow(2,n,r)+1)*pow(3,-1,r)%r
    assert seed==33 and pow(seed,(r-1)//2,r)==r-1
    print("independent Band-2 nonsquare unit for the second degree at 47:",seed,flush=True)
    abstract_examples()
