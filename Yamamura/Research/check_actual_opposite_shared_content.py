"""Two opposite-label shared odd sites in one actual Q3 discriminant."""
from math import isqrt, lcm
from flint import nmod_poly
from sympy import factorint

S=138092796998468805865121295
N=S*S
# (prime, power exponent, leading digit, roots, conductors, first lifted
# values, divided digits, regular, singular, full unit, label exponent)
ROWS=[
    (131,24,29,(58,9),(5,65),(58,5249),(2,69),46,7,60,1),
    (211,22,14,(188,36),(5,105),(17068,15017),(200,157),143,172,120,3),
]


def square_char(x,p):
    v=pow(x%p,(p-1)//2,p)
    assert v in (1,p-1)
    return 1 if v==1 else -1


def powersum(X,n,f):
    C=X**0
    if n==0:return C,C-C
    u,v=powersum(X,n//2,f)
    w=(v*(1+u))%f
    z=u*u%f
    if n%2:return z*X%f,(w+z)%f
    return z,w


def period(p,H,G):
    X=nmod_poly([0,1],p)
    f=((H//X)*(X-1))*G
    fac=f.factor()[1]
    assert f(0) and all(e<=p for _,e in fac)
    period=p*lcm(*(p**g.degree()-1 for g,_ in fac))
    assert X.pow_mod(period,f)==1
    return period

def same_return():
    M=lcm(2,179,178)
    for p,a,b,roots,*_ in ROWS:
        X=nmod_poly([0,1],p)
        H=X*nmod_poly([pow(j,-1,p) for j in range(1,b+1)],p)
        G=(X-roots[0])*(X-roots[1])
        M=lcm(M,p,p-1,period(p,H,G))
    assert M.bit_length()==223
    P,Q,R,D=131**119195,211**108579,179**112023,2**838360
    lo=max(3829*P,2954*Q,2*R,3*D//2+1)
    hi=min(3830*P-1,2955*Q-1,3*R-1,7*D//4-1)
    s=isqrt(lo-1)+1
    s+=(S-s)%M
    n=s*s
    assert lo<n<hi and n.bit_length()==838361
    return n


def actual(n,data):
    p,a,b,roots,ds,wantlift,wantdigit,wantreg,wantsing,wantunit,k=data
    assert all(p%v for v in range(2,isqrt(p)+1)) and n%p and p%8==3
    P=p**a
    assert b*P<n<(b+1)*P<p*P and a>=2 and n%(P//p)
    X=nmod_poly([0,1],p)
    H=X*nmod_poly([pow(j,-1,p) for j in range(1,b+1)],p)
    expected=(X-roots[0])*(X-roots[1])
    z=period(p,H,expected)
    nn=1+(n-1)%z
    G=H.gcd(X.pow_mod(nn,H)-1)
    if G(1)==0:G//=X-1
    assert G==(X-roots[0])*(X-roots[1]) and roots[0]!=roots[1]
    for x,d in zip(roots,ds):
        assert n%d==0 and pow(x,d,p)==1
        assert all(pow(x,d//ell,p)!=1 for ell in factorint(d))
    z0=pow(roots[0],ds[0]//5,p)
    z1=pow(roots[1],ds[1]//5,p)
    assert z0!=1 and z1!=1 and pow(z0,k,p)==z1
    sign=square_char(k,5)
    assert (k,sign) in [(1,1),(3,-1)]
    c=(0,1) if sign==1 else (1,0)  # direct, reflected content parities
    mod=p*p
    m=n//(P//p)
    coeff=[pow(j//p,-1,mod) if j%p==0 else p*pow(j,-1,mod)%mod
           for j in range(1,m+1)]
    digits=[]
    for x,d,ylift in zip(roots,ds,wantlift):
        y=pow(x,p,mod)
        assert y==ylift and pow(y,d,mod)==1 and y%p==x
        u=pow(y,P//p,mod)
        assert u==y
        w=1
        asc=0
        for z in coeff:
            w=w*u%mod
            asc=(asc+z*w)%mod
        desc=0
        for z in reversed(coeff):
            desc=(desc*u+z)%mod
        assert asc==desc*u%mod and asc%p==0 and asc
        digits.append(asc//p)
    assert tuple(digits)==wantdigit

    denom=(X-1)*G
    red,rem=divmod(X.pow_mod(nn,H*denom)-1,denom)
    assert not rem
    _,direct=powersum(X,nn,H*G)
    red2,rem2=divmod(direct,G)
    assert not rem2 and red2==red
    deg=n-1-G.degree()
    regular=pow(int(H.leading_coefficient()),(deg-red.degree())%(p-1),p)*int(H.resultant(red))%p
    if deg*H.degree()%2:regular=-regular%p
    sing=digits[0]*digits[1]%p
    unit=regular*sing%p
    assert (regular,sing,unit)==(wantreg,wantsing,wantunit)
    assert square_char(unit,p)==1
    print("actual mixed contacts",p,"orders",ds,"digit count",m,"digits",digits,
          "same label",sign==1,"direct/reflected contents",c,"unit",unit,flush=True)
    return c


if __name__=="__main__":
    assert S%2 and 6*(1<<(N.bit_length()-1))<4*N<7*(1<<(N.bit_length()-1))
    assert [actual(N,row) for row in ROWS]==[(0,1),(1,0)]
    r,e=179,23
    assert all(r%j for j in range(2,isqrt(r)+1))
    assert N%r and 2*r**e<N<3*r**e
    d=(pow(2,N,r)+1)*pow(3,-1,r)%r
    assert d==159 and square_char(d,r)==-1
    print("independent Band-2 nonresidue",r,d,flush=True)
    n=same_return()
    print("second exact return: degree bit length",n.bit_length(),flush=True)
    assert [actual(n,(row[0],a,*row[2:])) for row,a in zip(ROWS,[119196,108580])]==[(0,1),(1,0)]
    assert n%179 and 2*179**112023<n<3*179**112023
    assert (pow(2,n%178,179)+1)*pow(3,-1,179)%179==159
