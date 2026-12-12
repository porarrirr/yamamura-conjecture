"""Explicit mixed-core wild rank, with square-root-gap arithmetic controls."""
from fractions import Fraction
from functools import cache
from math import gcd,isqrt,lcm,prod

from flint import fmpz_poly, nmod_poly
from sympy import Poly,Symbol,cyclotomic_poly,divisors,factorint

Z=Symbol("z")
CERT={
  8339391454704319023534285529:(2,2,2,3,7,19687,37181,67814797792426093),
  67814797792426093:(2,2,3,3,149,277,45641082139),
  45641082139:(2,3,47,161847809),
}

@cache
def prime(p):
    if p not in CERT:
        assert 2<=p<10**9
        return all(p%d for d in range(2,isqrt(p)+1))
    fs=CERT[p]
    assert prod(fs)==p-1 and all(prime(q) for q in fs)
    return any(pow(a,p-1,p)==1 and all(gcd(pow(a,(p-1)//q,p)-1,p)==1
               for q in set(fs)) for a in range(2,300))


@cache
def poly(n):
    return Poly(cyclotomic_poly(n,Z),Z)


def symbol(v,r):
    ch=pow(v%r,(r-1)//2,r)
    assert ch in (1,r-1)
    return 1 if ch==1 else -1


def band(n,r):
    P=1
    while P*r<=n:
        P*=r
    return n//P


def atom(d,s,k):
    rad=prod(int(z) for z in factorint(d))
    return int(poly(2*rad*s).eval(2**((d//rad)*s**(k-1))))


def gap_control(d,s,k):
    rad=prod(int(z) for z in factorint(d))
    central=poly(2*rad*s)
    coeff=[int(v) for v in central.all_coeffs()]
    h=(len(coeff)-1)//2
    assert coeff[0]==1 and coeff[1]%2==1
    x=2**((d//rad)*s**(k-1))
    c=[Fraction(1)]
    for j in range(1,h+1):
        c.append((Fraction(coeff[j])-sum(c[i]*c[j-i] for i in range(1,j)))/2)
        assert c[j].denominator==2**(2*j-j.bit_count())
    A=1+sum(abs(z) for z in coeff[1:])
    assert x>8*(2*A)**(h+1)*2**(2*h)
    v=int(central.eval(x))
    y=isqrt(v)
    assert y*y<v<(y+1)*(y+1)
    truncated=sum(c[i]*x**(h-i) for i in range(h+1))
    assert truncated.denominator==c[h].denominator
    return v


def direct_small():
    m,p,a,r=9,5,1,83
    n=m*p**(2*a)
    assert band(n,r)==2
    X=nmod_poly([0,1],r)
    H=(X+pow(2,-1,r)*X*X)**r
    for d in divisors(m):
        for j in (1,2):
            V=nmod_poly([int(c) for c in reversed(poly(d*p**j).all_coeffs())],r)
            A=int(V.resultant(H))
            v=int(V(-2))*pow(2,-V.degree(),r)%r
            assert A==v


def mixed_fixture():
    m,s,b,a=9,7,2,1
    p=8339391454704319023534285529
    n=m*p*p
    aux=(439427,5749,134171,50591,136621,135277)
    assert all(prime(r) and r%s==2 for r in aux) and prime(p)
    assert p%lcm(*(r-1 for r in aux))==s**b
    B=1<<(n.bit_length()-1)
    assert 3*B<2*n and 4*n<7*B
    assert all(band(n,r)==1 for r in (2,3,5,7))
    positions=[(d,j) for d in divisors(m) for j in range(1,2*a+1)]
    tame=[int(poly(2*d).eval(2)) for d in divisors(m) if d>1]
    logs=[]
    for d,j in positions:
        values=[atom(d,s,k) for k in range(b*(j-1)+1,b*j+1)]
        assert isqrt(values[-1])**2!=values[-1]
        logs.append(prod(values))
    assert all(gcd(u,v)==1 for i,u in enumerate(logs) for v in logs[:i]+tame)
    for i,r in enumerate(aux):
        assert band(n,r)==2
        tame_signs=[symbol(t,r) for t in tame]
        signs=[]
        for ix,(d,j) in enumerate(positions):
            f=poly(d)
            z0=pow(-2,p**(j-1),r)
            z1=pow(-2,p**j,r)
            u0=int(f.eval(z0))%r
            u1=int(f.eval(z1))%r
            v=u1*pow(u0,-1,r)%r
            assert v==logs[ix]%r
            signs.append(symbol(v,r))
        assert all(x==1 for x in tame_signs)
        assert signs==[-1 if ix==i else 1 for ix in range(len(positions))]
        print(r,tame_signs,signs,flush=True)
    assert n==625909048513158763871990608679903050063758876244489288569
    L=lcm(*range(1,m+1))
    H=fmpz_poly([0]+[L//j for j in range(1,m+1)])
    W=fmpz_poly([1]*m).resultant(H)
    assert 0<W<p and int(H(1))%p!=0
    print("strict Q3 mixed n",n,"wild rank modulo tame",len(positions),
          "all packet norms units through 7 and at the new degree prime",flush=True)


if __name__=="__main__":
    for d in (1,3,9,25,45):
        gap_control(d,7,4)
    direct_small()
    mixed_fixture()
