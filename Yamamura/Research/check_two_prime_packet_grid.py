"""Exact mixed prime-layer, unequal ramified gate and square-gap controls."""
from functools import cache
from itertools import product
from math import gcd,isqrt,lcm,prod
from time import monotonic

from flint import fmpz_poly,nmod_poly
from sympy import isprime,factorint,primerange


def power_band(n,r):
    P=1
    e=0
    while P*r<=n:
        P*=r
        e+=1
    return n//P,P,e


def q3(n):
    Q=1<<(n.bit_length()-1)
    return 6*Q<=4*n<7*Q


def atoms(m,a,b):
    out=[]
    for i,j in product(range(2*a+1),range(2*b+1)):
        if not(i or j):
            if m>1:out.append(3*(2**m+1))
            continue
        x=2**(m*3**max(i-1,0)*5**max(j-1,0))
        if not j:z=x*x-x+1
        elif not i:z=x**4-x**3+x*x-x+1
        else:z=x**8+x**7-x**5-x**4-x**3+x+1
        out.append(z)
    return out


def atom_controls():
    for m,a,b in product((1,9,25,49),(1,2),(1,2)):
        V=atoms(m,a,b)
        for i,x in enumerate(V):
            assert x>0 and isqrt(x)**2!=x
            for y in V[:i]:
                g=gcd(x,y)
                while g%3==0:g//=3
                while g%5==0:g//=5
                assert g==1
        for i,j in product(range(2*a),range(2*b)):
            y=2**(m*3**i*5**j)
            P=y**8+y**7-y**5-y**4-y**3+y+1
            if y%16==0:
                V=y**4+y**3//2-y**2//8-7*y//16
                assert (V-1)**2<P<V*V
            else:
                assert y in (2,8) and isqrt(P)**2<P
            W=y*y-y//2
            assert W*W<y**4-y**3+y*y-y+1<(W+1)**2
    print("mixed and pure exact dyadic gaps; gcds supported only at 3,5",flush=True)


def char_row(vals,r):
    w=0
    for i,x in enumerate(vals):
        u=pow(x%r,(r-1)//2,r)
        assert u in (1,r-1)
        w|=(u==r-1)<<i
    return w


def rank(v):
    piv={}
    for x in v:
        while x:
            j=x.bit_length()
            if j not in piv:
                piv[j]=x
                break
            x^=piv[j]
    return len(piv)


def direct_ratios(m,p,q,a,b,r):
    k=2*a; l=2*b
    # Negative signs are handled exactly, before any character reduction.
    z=[[pow(-2,m*p**i*q**j,r)-1 for j in range(l+1)] for i in range(k+1)]
    out=[]
    for i,j in product(range(k+1),range(l+1)):
        if not(i or j):
            if m==1:continue
            v=z[0][0]*pow(-3,-1,r)%r
            deg=m-1
        elif not i:
            v=z[0][j]*pow(z[0][j-1],-1,r)%r
            deg=m*q**(j-1)*(q-1)
        elif not j:
            v=z[i][0]*pow(z[i-1][0],-1,r)%r
            deg=m*p**(i-1)*(p-1)
        else:
            v=z[i][j]*z[i-1][j-1]*pow(z[i-1][j]*z[i][j-1],-1,r)%r
            deg=m*p**(i-1)*q**(j-1)*(p-1)*(q-1)
        out.append(v*pow(pow(2,deg,r),-1,r)%r)
    return out


def small_actual():
    tests=0
    for m,p,q in ((1,5,7),(1,7,11),(1,11,13),(9,5,7),(9,7,11),(25,5,7),(25,7,11)):
        # This direct polynomial control needs new primes p,q prime to m.
        if gcd(m,p*q)!=1:continue
        n=m*(p*q)**2
        phi=fmpz_poly.cyclotomic(p*q)
        for r0 in primerange(5,200):
            r=int(r0)
            d,R,_=power_band(n,r)
            if n%r==0 or d!=2:continue
            try:exp=direct_ratios(m,p,q,1,1,r)
            except ValueError:continue
            A=[0]*(2*R+1); A[R]=1; A[2*R]=pow(2,-1,r)
            A=nmod_poly(A,r)
            vals=[]
            for i,j in product(range(3),range(3)):
                if not(i or j):
                    if m==1:continue
                    P=nmod_poly([1]*m,r)
                elif not i:
                    B=m*q**(j-1)
                    P=nmod_poly([int(k%B==0) for k in range(B*(q-1)+1)],r)
                elif not j:
                    B=m*p**(i-1)
                    P=nmod_poly([int(k%B==0) for k in range(B*(p-1)+1)],r)
                else:
                    B=m*p**(i-1)*q**(j-1)
                    row=[0]*(phi.degree()*B+1)
                    for k,x in enumerate(phi):row[k*B]=int(x)%r
                    P=nmod_poly(row,r)
                vals.append(int(P.resultant(A%P)))
            assert vals==exp,(m,p,q,r,vals,exp)
            tests+=len(vals)
    assert tests>=60
    print("actual normalized direct mixed packet resultants",tests,flush=True)


def reciprocal_harmonic(d,p):
    return nmod_poly([0]+[pow(i,-1,p) for i in range(1,d+1)],p)


def exact_unit_small(n,r):
    d,_,_=power_band(n,r)
    H=reciprocal_harmonic(d,r)
    X=nmod_poly([0,1],r)
    G=H.gcd(X.pow_mod(n,H)-1)
    if n%r and G(1)==0:
        G=G//nmod_poly([-1,1],r)
    return G.degree()==0


def nonmultiple_ramified_controls():
    for m,d in product((1,9,25,49),(1,2,3,4,7,8,11,14,23,31)):
        L=lcm(*range(1,d+1))
        H=fmpz_poly([0]+[L//i for i in range(1,d+1)])
        P=fmpz_poly([-1]+[0]*(m-1)+[1])
        assert P.resultant(H)!=0
    m,p,d=9,13,4
    H=reciprocal_harmonic(d,p)
    X=nmod_poly([0,1],p)
    assert H.gcd(X.pow_mod(m,H)-1).degree()==0
    for s0 in primerange(p**d,700000):
        s=int(s0)
        n=m*(p*s)**2
        if q3(n) and power_band(n,p)[0]==d:
            assert exact_unit_small(n,p) and exact_unit_small(n,s)
            print("actual unequal ramified bands",m,p,s,n,
                  power_band(n,p),power_band(n,s),flush=True)
            return
    raise ArithmeticError("no ramified control")


@cache
def lucas(p):
    if p==2:return
    assert 2<p<2**64 and isprime(p)
    fs=factorint(p-1)
    assert p-1==prod(r**k for r,k in fs.items())
    for r in fs:lucas(int(r))
    assert any(pow(a,p-1,p)==1 and
               all(pow(a,(p-1)//r,p)!=1 for r in fs)
               for a in range(2,600))


CONTROLS=[
    (1,12178486850217095411,12137682164217257653,
     (53,89,2003,113,1097,653,2843,647),(148,86,75,150,21,62,217,57)),
    (9,7290366879064116851,6763775370945520933,
     (53,89,2003,113,1097,653,2843,647,1997),(177,459,110,333,63,42,2,413,433)),
    (25,5644390269318937139,5377916908964824229,
     (89,113,2003,419,647,1097,653,2843,4133),(81,97,238,310,115,403,109,293,86)),
]


def large_actual():
    for m,p,q,rs,rows in CONTROLS:
        lucas(p);lucas(q)
        assert gcd(p*q,m)==1 and p!=q
        n=m*(p*q)**2
        assert q3(n) and power_band(n,3)[0]==1
        assert all(isprime(r) and r%3==2 and r%5!=1 and n%r and
                   (p-3)%(r-1)==0 and (q-5)%(r-1)==0 and
                   power_band(n,r)[0]==2 for r in rs)
        y=[char_row(direct_ratios(m,p,q,1,1,r),r) for r in rs]
        assert tuple(y)==rows and rank(y)==8+(m>1)
        assert y==[char_row(atoms(m,1,1),r) for r in rs]
        assert all(any((u&v).bit_count()%2 for v in y)
                   for u in range(1,1<<len(y)))
        low=[r for r in (3,5,7,11,13) if exact_unit_small(n,r)]
        print("exact grid rank",len(y),"core",m,"degree",n,"rows",rows,
              "bands",[(r,power_band(n,r)[2]) for r in rs],
              "unit small primes",low,flush=True)


if __name__=="__main__":
    t=monotonic()
    atom_controls()
    small_actual()
    nonmultiple_ramified_controls()
    large_actual()
    print("PASS",round(monotonic()-t,3),"s",flush=True)
