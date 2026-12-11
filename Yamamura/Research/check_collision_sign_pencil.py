"""Exact global constant pencil and actual local two-sign controls."""
from hashlib import sha256
from math import gcd, isqrt, lcm
from time import monotonic

from flint import fmpq_poly, fmpz_mat, fmpz_poly, nmod_poly


def prime(p):
    return p>=2 and all(p%j for j in range(2,isqrt(p)+1))


def chi(a,p):
    a=pow(int(a)%p,(p-1)//2,p)
    return -1 if a==p-1 else a


def one_factor(p,x,H,u,R):
    assert prime(p) and len(u)==2
    u1,u2=u
    assert u1%p and u2%p and R%p
    ang=u1*u2%p
    assert chi(R*ang,p)==1
    signs=chi(-ang,p),chi(-ang*int(H(1)),p)
    assert signs==(-1,1)
    return R*ang%p,signs


def exact_pencil():
    n,p,s,w=25,31,4,4572551
    m=n-1
    L=lcm(*range(1,n+1))
    G=fmpz_poly([1]*n)
    A=fmpz_poly([L]+[L//j for j in range(1,n+1)])
    X=fmpz_poly([0,1])
    assert A.derivative()==L*G
    original=int(G.resultant(A))
    g,b,_=fmpq_poly(A%G).xgcd(fmpq_poly(G))
    assert g==1
    B=b*original
    bs=list(B)
    assert all(z.denominator==1 for z in bs)
    contents=gcd(*(int(z.numerator) for z in bs))
    assert contents==31
    assert (fmpz_poly([int(z.numerator) for z in bs])*A)%G==original

    cols=[]
    u=-A%G
    for _ in range(m):
        cols.append([u[j] for j in range(m)])
        u=u*X%G
    R=fmpz_mat(list(map(list,zip(*cols)))).charpoly()
    assert R.degree()==m and int(R[0])==original
    Dcrit=abs(int(R.resultant(R.derivative())))
    assert Dcrit>0
    while Dcrit%p==0:
        Dcrit//=p
    T=lcm(Dcrit,8,5,w*w)
    c=T*(p*s*L*pow(T,-1,p*p)%(p*p))
    assert 0<c<T*p*p and c%(p*p)==p*s*L%(p*p)
    assert int(R(c))%(w*w)==original%(w*w)
    assert prime(w) and original%w==0 and original%(w*w)!=0

    # Independent direct modular stationary resultant at the chosen collision.
    f=nmod_poly([1]+[pow(j,-1,p) for j in range(1,n+1)],p)
    S=nmod_poly([1]*n,p)
    H=S.gcd(f)
    x=nmod_poly([0,1],p)
    assert H==(x-2)*(x-4)
    assert chi(H(1),p)==-1
    units=[]
    for y in (2,4):
        z=pow(y,p,p*p)
        assert pow(z,n,p*p)==1 and z%p==y
        v=(1+sum(pow(z,j,p*p)*pow(j,-1,p*p)
                 for j in range(1,n+1))+p*s)%(p*p)
        assert v%p==0 and v!=0
        units.append(v//p)
    regular=int((S//H).resultant(f))
    val,signs=one_factor(p,x,H,units,regular)
    assert (units,regular,val)==([14,10],1,16)
    shifted=int(R(c))
    assert shifted%(p**2)==0 and (shifted//(p**2))%p==L**m*val%p
    print("global exact constant shift: collision set {31}, unit",val,
          "Hasse",signs,"other odd valuation at",w,
          "shift bits",c.bit_length(),"sha256(hex shift)",sha256(hex(c).encode()).hexdigest(),
          flush=True)


def actual_local():
    q,p=7307,102299
    n=q*q
    assert prime(q) and p==14*q+1
    scale=1 << (n.bit_length()-1)
    assert 3*scale < 2*n and 4*(n+1) < 7*scale
    b,rem=divmod(n,p)
    inv=[0,1]+[0]*(p-2)
    for j in range(2,p):
        inv[j]=(-(p//j)*inv[p%j])%p
    assert all(j*inv[j]%p==1 for j in range(1,p))
    X=nmod_poly([0,1],p)
    K=nmod_poly(inv[1:b+1],p)
    S=K.gcd(X.pow_mod(n,K)-1)
    roots=(82597,64415)
    H=(X-roots[0])*(X-roots[1])
    assert S==H and chi(H(1),p)==-1 and H(1)==74651
    xh=(X-1)*H
    rempoly,rest=divmod(X.pow_mod(n,xh*K)-1,xh)
    assert not rest
    regular=(int(K.resultant(rempoly))*
             pow(int(K.leading_coefficient()),n-3-rempoly.degree(),p)*
             pow(int(H[0]),-1,p))%p
    assert regular==11181 and chi(regular,p)==1
    units=[]
    for x in roots:
        z=pow(x,p,p*p)
        assert pow(z,n,p*p)==1 and z%p==x
        through_p=sum(pow(z,p*j,p*p)*pow(j,-1,p*p) for j in range(1,b+1))
        ell=pow(x,b,p)
        geom=(ell-1)*pow(x-1,-1,p)%p
        full=tail=0
        power=1
        for j in range(1,p):
            power=power*x%p
            full=(full+power*inv[j])%p
            if j<=rem:
                tail=full
        value=(p+through_p+p*(geom*full+ell*tail))%(p*p)
        assert value%p==0 and value!=0
        units.append(value//p)
    assert units==[93088,33108]
    val,signs=one_factor(p,X,H,units,regular)
    assert val==56322
    later=[u-1 for u in units]
    val2,signs2=one_factor(p,X,H,later,regular)
    assert (val2,signs2)==(80134,(-1,1))
    assert b+2<q and p%q==1 and p%(q*q)!=1
    print("actual n=7307² at p=102299: depths 1,1; signed locally square",val,signs,
          "; scaled digits",later,val2,signs2)


def main():
    start=monotonic()
    exact_pencil()
    actual_local()
    print(f"exact FLINT/Python PASS in {monotonic()-start:.3f}s")


if __name__=="__main__":
    main()
