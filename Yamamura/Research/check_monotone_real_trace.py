"""Exact real divided-difference indices and actual odd-valuation controls."""
from functools import lru_cache
from math import lcm, isqrt
from itertools import combinations
from flint import fmpz_poly, fmpq_poly, fmpz_mat, nmod_poly
from sympy import Poly, Symbol, cyclotomic_poly, divisors


Y=Symbol("Y")


@lru_cache(maxsize=None)
def trace_poly(a):
    """a[0]+sum a[j]*(z^j+z^-j), as a polynomial in z+z^-1."""
    x=fmpz_poly([0,1])
    t,u=fmpz_poly([2]),x
    v=fmpz_poly([a[0]])
    for c in a[1:]:
        v+=u*c
        t,u=u,x*u-t
    return v


@lru_cache(maxsize=None)
def cyclo(d):
    return fmpz_poly(list(map(int,Poly(cyclotomic_poly(d,Y),Y).all_coeffs()))[::-1])


@lru_cache(maxsize=None)
def real_cyclo(d):
    c=cyclo(d)
    h=c.degree()//2
    return trace_poly(tuple(c[h+j] for j in range(h+1)))


@lru_cache(maxsize=None)
def denominator(n):
    return lcm(*range(1,n+1))


@lru_cache(maxsize=None)
def harmonic_fold(n,d):
    L=denominator(n)
    v=[0]*d
    for j in range(1,n+1):
        v[j%d]+=L//j
    return tuple(v)


def shifted(v,c):
    return (v[0]+c,)+v[1:]


def trace_square(v):
    d=len(v)
    w=(fmpz_poly(list(v))*fmpz_poly([v[0]]+list(v[:0:-1]))).coeffs()
    u=[0]*d
    for j,c in enumerate(w):
        u[j%d]+=c
    assert u[1:]==u[:0:-1]
    return trace_poly(tuple(u[:(d+1)//2]))


def char_at(f,g):
    d=f.degree()
    M=fmpz_mat(d,d)
    v=g%f
    for j in range(d):
        for k,c in enumerate(v.coeffs()):
            M[k,j]=c
        v=(v*fmpz_poly([0,1]))%f
    return M.charpoly()


def cross(n,d,e,T,real=True,power=1):
    v,w=[shifted(harmonic_fold(n,j),T) for j in (d,e)]
    G,H=(real_cyclo(d),real_cyclo(e)) if real else (cyclo(d),cyclo(e))
    A,B=(trace_square(v),trace_square(w)) if real else (fmpz_poly(list(v)),fmpz_poly(list(w)))
    r=int(char_at(G,A).resultant(char_at(H,B)))
    c=int(G.resultant(H))**power
    assert c and r%c==0
    return r//c


def interpolate_integer_values(v):
    """Newton forward differences, then check all coefficients integral."""
    t=fmpq_poly([0,1])
    basis=fmpq_poly([1])
    out=fmpq_poly()
    i=0
    while v:
        out+=basis*v[0]
        basis=basis*(t-i)/(i+1)
        v=[y-x for x,y in zip(v,v[1:])]
        i+=1
    assert all(x.denominator==1 for x in out.coeffs())
    return fmpz_poly([int(x) for x in out.coeffs()])


def archimedean_controls():
    n,d,e=25,5,25
    L=denominator(n)
    N=real_cyclo(d).degree()*real_cyclo(e).degree()
    T=interpolate_integer_values([cross(n,d,e,t) for t in range(N+1)])
    assert T.degree()==N and all(c>0 for c in T.coeffs())
    h=sum(L//j for j in range(1,n+1))
    S=Poly.from_list([int(x) for x in T.coeffs()[::-1]],Y)
    assert S.count_roots(-h,0)==N and T(-h)!=0
    assert T(L)==cross(n,d,e,L)
    cubic=cross(n,d,e,L,power=3)
    scale=int(real_cyclo(d).resultant(real_cyclo(e)))**2
    assert cubic>0 and cubic*scale==int(T(L))
    print("n=25 real cubic cut:",cubic.bit_length(),"bits")
    # Opposite directions of non-domination at two ordinary primes.
    cr=cross(n,d,e,L,False)
    re=int(T(L))
    assert abs(cr).bit_length()==2744 and re.bit_length()==1380
    assert cr%101==0 and re%101!=0
    assert cr%599!=0 and re%599==0
    print("n=25 real shift roots certified (Sturm):",N,
          "interval",(-h,0),"; incomparable cuts at 101 and 599")


def ramified_cubic_control():
    n,d,e,p=63,3,9,3
    L=denominator(n)
    first=cross(n,d,e,L)
    cube=cross(n,d,e,L,power=3)
    D=int(real_cyclo(d).resultant(real_cyclo(e)))
    assert abs(D)==3 and first==cube*D*D
    def vp(x):
        v=0
        while x%p==0:
            x//=p
            v+=1
        return v
    print("n=63 real via 3,9: v3(first), v3(cubic)",vp(first),vp(cube))
    assert vp(first)-vp(cube)==2


def higher_divided_difference_control():
    n=9
    B=trace_square(shifted(harmonic_fold(n,n),denominator(n)))
    Phi=cyclo(n)
    Z=fmpz_poly([0,1])
    traces=[(Z**j+Z**(n-j))%Phi for j in range(1,(n+1)//2)]
    value=fmpz_poly([1])
    for x,y,z in combinations(traces,3):
        e1=(x+y+z)%Phi
        h2=(x*x+y*y+z*z+x*y+x*z+y*z)%Phi
        row=(B[2]+B[3]*e1+B[4]*h2)%Phi
        assert row
        value=(value*row)%Phi
    assert value.degree()==0 and int(value[0])>0
    print("n=9 product of all second divided differences:",int(value[0]))


def modpoly(f,p):
    return nmod_poly([int(a%p) for a in f.coeffs()],p)


def evalmod(G,P,H):
    y=nmod_poly([0],G.modulus())
    for a in reversed(G.coeffs()):
        y=(P*y+a)%H
    return y


def trace_square_mod(v,p):
    d=len(v)
    u=[0]*d
    w=(nmod_poly(list(v),p)*nmod_poly([v[0]]+list(v[:0:-1]),p)).coeffs()
    for i,c in enumerate(w):
        u[i%d]=(u[i%d]+int(c))%p
    assert u[1:]==u[:0:-1]
    x=nmod_poly([0,1],p)
    t,r=nmod_poly([2],p),x
    b=nmod_poly([u[0]],p)
    for c in u[1:(d+1)//2]:
        b+=r*c
        t,r=r,x*r-t
    return b


def large_witness_controls():
    n,d,K=111**2,9,13
    assert 6*2**K<=4*n<7*2**K and n%d==0
    L=denominator(n)
    b=trace_square(shifted(harmonic_fold(n,d),L))
    td=real_cyclo(d)
    norm=int(td.resultant(b))
    assert norm>0
    C=char_at(td,b)
    ds=[int(j) for j in divisors(n) if j not in (1,d)]
    for p in (19387,19423):
        assert p>n and all(p%k for k in range(2,isqrt(p)+1))
        assert norm%p==0 and norm%(p*p)!=0
        vals=[]
        for e in ds:
            v=shifted(harmonic_fold(n,e),L)
            w=tuple(int(a%p) for a in v)
            H=modpoly(real_cyclo(e),p)
            B=trace_square_mod(w,p)%H
            R=H.resultant(evalmod(modpoly(C,p),B,H))
            # Direct resultant and independent complex gcd of the original fold.
            assert R and H.resultant(B)
            assert modpoly(cyclo(e),p).gcd(nmod_poly(list(w),p)).degree()==0
            vals.append(int(R))
        print("actual witness",n,d,p,"norm/p mod p",norm//p%p,
              "complement trace residues",list(zip(ds,vals)))


if __name__=="__main__":
    archimedean_controls()
    ramified_cubic_control()
    higher_divided_difference_control()
    large_witness_controls()
