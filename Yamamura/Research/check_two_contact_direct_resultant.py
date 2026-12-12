#!/usr/bin/env python3
"""Direct two-contact character checks using short p² folds."""
from flint import fmpz_poly, fmpz_mat, nmod_poly, fmpz_mod_poly_ctx
from math import lcm

def chi(x,p):
    a=pow(int(x)%p,(p-1)//2,p)
    assert a in (1,p-1)
    return 1 if a==1 else -1

def word(g,x,u,R,p):
    # Trace and norm in the split or nonsplit quadratic contact algebra.
    def trace(w):
        a=w%g
        return (2*int(a[0])-int(g[1])*int(a[1]))%p
    s=trace(x)
    t=int(g.resultant(x))
    dt=(s*s-4*t)%p
    L0=R*trace(u)%p
    Lx=R*(s*trace(u)-trace(u*x))%p
    assert L0 or Lx
    j2=R
    x2=R*t%p
    k2=R*int(g.resultant(1-x))%p
    discr=((j2+x2-k2)**2-4*j2*x2)%p
    assert discr==dt*R*R%p and discr
    return L0,Lx,j2,x2,k2,dt,discr

def normalized_contacts(n,p):
    assert n%p and n>=p
    pe=1; e=0
    while pe*p<=n:
        pe*=p;e+=1
    b=n//pe; xx=nmod_poly([0,1],p)
    a=nmod_poly([0]+[pow(j,-1,p) for j in range(1,b+1)],p)
    g=a.gcd(xx.pow_mod(n,a)-1)
    if g.degree() and int(g(1))==0:
        g,rem=divmod(g,xx-1)
        assert not rem
    assert g.degree()==2
    # Recover the regular product without forming a degree-n polynomial.
    lc=int(a.leading_coefficient()); aaa=a*pow(lc,-1,p)
    r=xx.pow_mod(n,(xx-1)*g*aaa)-1
    h,rem=divmod(r,(xx-1)*g)
    assert not rem
    regular=pow(lc,n-3,p)*int(aaa.resultant(h))%p
    assert regular
    # Hensel lift the monic contact factor; (X^n-1)'=n/X on its roots.
    R2=fmpz_mod_poly_ctx(p*p); X=R2([0,1])
    g0=R2([int(j) for j in g.coeffs()])
    rem=X.pow_mod(n,g0)-1
    assert all(int(t)%p==0 for t in rem.coeffs())
    remp=nmod_poly([int(t)//p for t in rem.coeffs()],p)
    delta=(remp*g.derivative()*xx*pow(n,-1,p))%g
    lift=g0+p*R2([int(t) for t in delta.coeffs()])
    assert X.pow_mod(n,lift)==1
    # Coordinate X here is z=x^(p^e). The second p-level uses z^(p^-1).
    w=X.pow_mod(pow(p,-1,n),lift)
    s=R2([])
    for j in range(n//(pe//p),0,-1):
        c=pow(j//p,-1,p*p) if j%p==0 else p*pow(j,-1,p)
        s=(s*w+c)%lift
    s=(s*w+pe)%lift
    assert all(int(t)%p==0 for t in s.coeffs())
    u=nmod_poly([int(t)//p for t in s.coeffs()],p)
    nrm=int(g.resultant(u))
    assert nrm # both depths are one
    x=xx.pow_mod(pow(pe,-1,n),g)
    L0,Lx,j2,x2,k2,dt,delta_word=word(g,x,u,regular,p)
    unit=regular*nrm%p
    assert chi(unit,p)==1
    signs=(chi(-j2*delta_word,p),chi(-k2*delta_word,p))
    # Independent local contact factor character from the diagonalized
    # order-two trace Gram: determinant chi(delta)*chi(N(u)).
    C=chi(dt,p)*chi(nrm,p)*chi(-1,p)
    D=C*chi(g.resultant(1-x),p)
    assert signs==(C,D)
    return signs,(j2,x2,k2),(L0,Lx),dt,unit,b

def synthetic():
    p=5;x=nmod_poly([0,1],p)
    for g in (nmod_poly([1,0,1],p),nmod_poly([3,0,1],p)):
        # Split x²+1, nonsplit x²−2. In both cases trace(x)=0.
        L0,Lx,*_=word(g,x,x,1,p)
        assert L0==0 and Lx!=0
    print('split and quadratic first-jet cancellation controls PASS')

def literal_small_pencils():
    # Coefficients at the original degree, not evaluated or inferred
    # from real trace minors. The inverse of 1-X is cleared by n.
    n=25; m=n-1;L=lcm(*range(1,n+1))
    xx=fmpz_poly([0,1]);G=fmpz_poly([1]*n)
    A=fmpz_poly([L]+[L//i for i in range(1,n+1)])
    vv=[]
    for denom,scale,nb in ((fmpz_poly([1]),1,1),(xx**(n-1),1,1),
                            (fmpz_poly(list(range(n-1,0,-1))),n,n)):
        z=(-A*denom)%G
        cols=[]
        for _ in range(m):
            c=z.coeffs()
            cols.append(c+[0]*(m-len(c)))
            z=(z*xx)%G
        C=fmpz_mat([list(r) for r in zip(*cols)]).charpoly()
        w=[]
        for i in (0,1,2):
            num=nb*C[i]; den=scale**(m-i)
            assert num%den==0
            w.append(num//den)
        vv.append(w)
    (W,J,Q),(W1,H,X2),(W2,K,K2)=vv
    assert W==W1==W2 and W.gcd(J)==31
    assert J.gcd(H).gcd(31)==31 and (J//31)%31!=0
    linear=Q+X2-K2
    delta=(linear**2-4*Q*X2)%31
    assert chi(delta,31)==1
    numerator=Q*H**2-linear*H*J+X2*J**2
    quotient,remainder=divmod(numerator,W)
    assert not remainder and quotient%31==(-delta)%31
    unit=W//(31*31)
    assert W%(31*31)==0 and chi(unit,31)==-1
    print('literal n=25 scalar corank-two jets check; p=31 square hypothesis fails')

from collections import defaultdict
def q3(n):
 M=1<<(n.bit_length()-1)
 return 6*M<4*n<7*M
def words(n):
 M=1<<(n.bit_length()-1);base=16
 def add(*xs):
  d=defaultdict(int)
  for x in xs:
   for j,v in x.items():d[j]+=v
  return {j:v%base for j,v in d.items() if v%base}
 def mul(x,y):
  d=defaultdict(int)
  for i,a in x.items():
   for j,b in y.items():d[(i+j)%n]+=a*b
  return {j:v%base for j,v in d.items() if v%base}
 def scale(x,c):return {j:c*v%base for j,v in x.items() if c*v%base}
 U={}
 for j in range(1,n//(M//8)+1):
  o=j;v=0
  while o%2==0:o//=2;v+=1
  if j==8:continue
  p=(j*(M//8)-M)%n
  U[p]=((8>>v)*pow(o,-1,base))%base
 T={0:1}
 inv=T
 for k in range(1,4):
  T=mul(T,U)
  inv=add(inv,scale(T,(-1)**k))
 inv=mul(inv,{(-M)%n:1})
 def tr(x):return (n*x.get(0,0)-sum(x.values()))%16
 def js(v):
  w=mul(inv,v);u=tr(w);f=tr(mul(w,w));assert (u*u-f)%2==0
  return u%8,((u*u-f)//2)%8
 J,R=js({0:1});H,V=js({1:1});_,K=js({0:1,1:-1})
 S=(R+V-K)%8
 D=(S*S-4*R*V)%8
 N=(R*H*H-S*H*J+V*J*J)%8
 return (J,H,R,V,K,S,D,N)
def check_dyadic_words():
    roots=[s for s in range(5,79,2) if q3(s*s)]
    assert roots==[5,7,21,29,41,57,59]
    for s in roots:
        assert words(s*s)==(7,3,5,1,0,6,0,0)
    print('seven small strict-Q3 direct-word residues PASS')

if __name__=='__main__':
    synthetic()
    literal_small_pencils()
    check_dyadic_words()
    fixtures=[(2025,17,(1,-1)),(2025,19,(1,1)),(2025,151,(-1,-1)),
              (1315485**2,811,(-1,1)),(9**322,17,(1,-1))]
    for n,p,want in fixtures:
        data=normalized_contacts(n,p)
        assert data[0]==want,(n,p,data,want)
        print('actual n bits',n.bit_length(),'p',p,'depth-one Q3/contact data',data)
