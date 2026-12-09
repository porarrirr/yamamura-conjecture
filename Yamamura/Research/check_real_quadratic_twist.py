from functools import reduce
from itertools import product
from math import gcd, lcm
import sympy as S

X,T,U=S.symbols('X T U')
def vp(a,p):
    assert a != 0
    v=0
    while a%p==0:
        a//=p; v+=1
    return v

def content(f):
    return reduce(gcd,map(abs,map(int,S.Poly(f,U).all_coeffs())))

def mixed(f,g):
    gt=sum(c*T**m[0]*U**(g.degree()-m[0]) for m,c in g.terms())
    return S.resultant(f.as_expr(),gt,T)

def actual(n,d,e,p):
    L=lcm(*range(1,n+1))
    A=S.Poly(L+sum((L//j)*X**j for j in range(1,n+1)),X)
    def chars(k):
        phi=S.Poly(S.cyclotomic_poly(k,X),X)
        a=A.rem(phi).as_expr()
        inv=sum(int(c)*X**((-m[0])%k) for m,c in A.terms())
        b=S.rem(a*inv,phi.as_expr(),X)
        f=S.Poly(S.resultant(phi.as_expr(),T-a,X),T)
        g=S.Poly(S.resultant(phi.as_expr(),T-b,X),T)
        fs=S.factor_list(g)[1]
        assert all(exp%2==0 for _,exp in fs)
        real=S.Poly(S.prod(z.as_expr()**(exp//2) for z,exp in fs),T).monic()
        assert abs(f.TC())==abs(real.TC())
        return f,real
    f,fr=chars(d);g,gr=chars(e)
    pc,pr=mixed(f,g),mixed(fr,gr)
    cc,cr=content(pc),content(pr)
    assert cc%cr==0 and cr**2%cc==0
    qc,qr=(int(S.resultant(h,U**2+1,U)) for h in (pc,pr))
    assert p%4==3 and vp(qc,p)==2*vp(cc,p) and vp(qr,p)==2*vp(cr,p)
    print(n,d,e,p,'norm valuations',vp(int(f.TC()),p),vp(int(g.TC()),p),'content valuations',vp(cc,p),vp(cr,p),'twist valuations',vp(qc,p),vp(qr,p))

def scalar_obstruction():
    n,p,w=441,883,-2
    assert S.isprime(p) and S.n_order(w%p,p)==n
    D={}
    for j in range(1,n):
        d=n//gcd(n,j)
        if d not in (441,49):continue
        z=pow(w,j,p); a=1; t=1
        for k in range(1,n+1):
            t=t*z%p; a=(a+t*pow(k,-1,p))%p
        D[j]=a
    aa=[a for j,a in D.items() if n//gcd(n,j)==441]
    bb=[a for j,a in D.items() if n//gcd(n,j)==49]
    ar=[a*D[n-j]%p for j,a in D.items() if j<n-j and n//gcd(n,j)==441]
    br=[a*D[n-j]%p for j,a in D.items() if j<n-j and n//gcd(n,j)==49]
    assert aa.count(0)==1 and 0 not in bb and 0 not in br
    ratios=lambda a,b:{x*pow(y,-1,p)%p for x in a for y in b}
    assert len(ratios(aa,bb))==883 and len(ratios(ar,br))==837
    assert all((x*x+y*y)%p for x in ar for y in br)
    assert all((x*x+y*y)%p for x in aa for y in bb)
    print('n=441 p=883: complex ratios 883/883; real ratios 837/883; both quadratic twists nonzero')

if __name__=='__main__':
    for a,b,c,d in product(range(7),repeat=4):
        r=min(a+b,c+d)
        z=min(a,c)+min(a,d)+min(b,c)+min(b,d)
        assert r<=z<=2*r
    print('2401 min inequalities passed')
    for args in [(9,3,9,7),(63,3,9,3),(99,3,9,19)]:actual(*args)
    scalar_obstruction()
