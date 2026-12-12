"""Exact cubic-seed, Band-2 and packet-rank controls for variable-prime inflation."""
from functools import cache
from itertools import product
from math import gcd, isqrt, lcm
from time import monotonic

from flint import nmod_poly
from sympy import factorint, isprime, primerange


def power_band(n,p):
    power=1
    e=0
    while power*p<=n:
        power*=p
        e+=1
    return n//power,power,e


def q3(n):
    t=1<<(n.bit_length()-1)
    return 6*t<=4*n<7*t


def v3(n):
    v=0
    while n%3==0:
        n//=3
        v+=1
    return v


def seeds(m,a):
    x=2**m
    out=[3*(x+1)] if m>1 else []
    tail=[]
    for _ in range(2*a):
        tail.append(x*x-x+1)
        x=x**3
    assert x==2**(m*3**(2*a))
    from math import prod
    assert (2**m+1)*prod(tail)==x+1
    return out+tail


def almost_disjoint_seeds(m,a):
    V=seeds(m,a)
    start=int(m>1)
    if start:
        assert v3(V[0])==2+v3(m) and v3(V[0])%2==0
        assert V[0]%8==3 and isqrt(V[0])**2!=V[0]
    for j,z in enumerate(V[start:]):
        assert v3(z)==1
        y=2**(m*3**j)
        assert (y-1)**2<z<y*y
        if y==2:
            assert z==3 and m==1 and j==0
        else:
            assert z%8==1 and (z//3)%8==3 and isqrt(z//3)**2!=z//3
    for i,x in enumerate(V):
        for y in V[:i]:
            assert gcd(x,y) in (1,3)


def geom(z,n,r):
    """Direct sum of powers by doubling, valid even when z−1 is a nonunit."""
    if n==0:return 1,0
    w,s=geom(z,n//2,r)
    a=w*w%r
    b=s*(1+w)%r
    return (a*z%r,(b+a)%r) if n%2 else (a,b)


def packet_residues(m,p,a,r):
    """Independent geometric evaluation at −2 with its true leading scale."""
    k=2*a
    out=[]
    if m>1:
        x=geom(-2,m,r)[1]
        out.append(x*pow(pow(2,m-1,r),-1,r)%r)
    for e in range(1,k+1):
        d=m*p**(e-1)
        q=pow(-2,d,r)
        x=geom(q,p,r)[1]
        out.append(x*pow(pow(2,d*(p-1),r),-1,r)%r)
    return out


def character_row(values,r):
    s=0
    for i,v in enumerate(values):
        assert v%r!=0
        x=pow(v,(r-1)//2,r)
        assert x in (1,r-1)
        s|=(x==r-1)<<i
    return s


def rank(rows):
    piv={}
    for s in rows:
        while s:
            j=s.bit_length()
            if j not in piv:
                piv[j]=s
                break
            s^=piv[j]
    return len(piv)


@cache
def lucas(p):
    """The chosen primes lie below 2^64; additionally replay Lucas recursively."""
    if p==2:return
    assert 2<p<2**64 and isprime(p)
    fs=factorint(p-1)
    from math import prod
    assert p-1==prod(f**e for f,e in fs.items())
    for f in fs:lucas(int(f))
    for g in range(2,500):
        if pow(g,p-1,p)==1 and all(pow(g,(p-1)//f,p)!=1 for f in fs):return
    raise ArithmeticError(("no quick primitive root control",p))


def unit_small(n,r):
    """Leading harmonic coefficient reduction without materializing huge n."""
    d,_,_=power_band(n,r)
    H=nmod_poly([0]+[pow(j,-1,r) for j in range(1,d+1)],r)
    X=nmod_poly([0,1],r)
    g=H.gcd(X.pow_mod(n,H)-1)
    if n%r and g(1)==0:
        # Root 1 is not stationary in this case. The gcd with X^n−1
        # has at most one identity-root factor.
        g=g//nmod_poly([-1,1],r)
    return g.degree()==0


def direct_small_packet_checks():
    checks=0
    for m,p in ((1,5),(1,7),(1,17),(1,43),(9,17),(9,19),(9,23),(25,11),(25,29)):
        n=m*p*p
        for r0 in primerange(5,160):
            r=int(r0)
            d,R,_=power_band(n,r)
            if d!=2 or n%r==0:continue
            # Literal leading coefficients of the normalized affine F_n.
            coeff=[0]*(n+1)
            coeff[R],coeff[2*R]=1,pow(2,-1,r)
            A=nmod_poly(coeff,r)
            q=[nmod_poly([1]*m,r)] if m>1 else []
            for e in (1,2):
                step=m*p**(e-1)
                q.append(nmod_poly([int(j%step==0) for j in range(step*(p-1)+1)],r))
            got=[int(P.resultant(A%P)) for P in q]
            expect=packet_residues(m,p,1,r)
            assert got==expect,(m,p,r,got,expect)
            checks+=len(q)
    assert checks>=40
    print("literal finite-field resultant comparisons",checks,flush=True)


CONTROLS=[
    (1,1,113683,(5,41),(3,1),(3,)),
    (9,1,38723,(5,41,89),(6,3,7),(3,)),
    (25,1,849671370127200547,(17,47,113),(6,7,5),(3,5)),
    (1,2,4291657417401761003,(5,41,89,101),(15,5,13,11),(3,)),
    (9,2,7019231425504057763,(11,53,71,89,113),(21,9,26,31,23),(3,)),
    (1,3,2640888507403,(5,41,53,89,101,131),(63,21,17,61,43,30),(3,)),
]


def check_large():
    for m,a,p,aux,rows,pool in CONTROLS:
        lucas(p)
        assert p>max(m,*aux,*pool) and isqrt(m)**2==m and m%2
        n=m*p**(2*a)
        assert q3(n)
        assert all(r%3==2 and n%r and (p-3)%(r-1)==0 and
                   power_band(n,r)[0]==2 and isprime(r) for r in aux)
        assert all(power_band(n,r)[0]==1 and unit_small(n,r) for r in pool)
        actual=[character_row(packet_residues(m,p,a,r),r) for r in aux]
        alternative=[character_row(seeds(m,a),r) for r in aux]
        k=2*a+int(m>1)
        assert tuple(actual)==rows and actual==alternative and rank(actual)==k
        # Every nonempty packet product is detected by at least one row.
        assert all(any((col&row).bit_count()%2 for row in actual)
                   for col in range(1,1<<k))
        # Top ramification reduces to H_m. Includes the identity required
        # in every nonzero p-layer polynomial after Frobenius collapse.
        G=nmod_poly([-1]+[0]*(m-1)+[1],p)
        H=nmod_poly([0]+[pow(j,-1,p) for j in range(1,m+1)],p)
        assert G.gcd(H).degree()==0
        low=[r for r in (3,5,7,11,13) if unit_small(n,r)]
        print("actual anchor",m,a,p,n,"rows",rows,"rank",k,
              "band exponents",[(r,power_band(n,r)[2]) for r in aux],
              "unit small primes",low,flush=True)


def main():
    t=monotonic()
    for m,a in product((1,9,25,49),(1,2,3,4)):
        almost_disjoint_seeds(m,a)
    direct_small_packet_checks()
    check_large()
    print("PASS",round(monotonic()-t,3),"s",flush=True)


if __name__=="__main__":
    main()
