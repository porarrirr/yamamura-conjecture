"""Exact Band-2 packet character matrix at variable pure prime powers."""
from math import gcd,isqrt,lcm,prod

from flint import nmod_poly


def prime(p):
    assert p>=2
    return all(p%d for d in range(2,isqrt(p)+1))


def chi(v,r):
    ans=pow(v%r,(r-1)//2,r)
    assert ans in (1,r-1)
    return 1 if ans==1 else -1


def band(n,r):
    P=1
    while P*r<=n:
        P*=r
    return n//P


def q3(n):
    M=1<<(n.bit_length()-1)
    return 3*M<2*n and 4*n<7*M


def constants(k):
    ds=[]
    for j in range(k):
        x=2**(3**j)
        b=x*x-x+1
        assert (x+1)*b==x**3+1 and b%3==0 and b%9==3
        if j==0:
            assert b==3
        else:
            assert x%72==8 and (b//3)%24==19 and isqrt(b//3)**2!=b//3
        assert all(gcd(b,e)==3 for e in ds)
        ds.append(b)
    return ds


def packets(p,k,r):
    values=[]
    for j in range(1,k+1):
        z=pow(-2,p**(j-1),r)
        v=sum_unit_ratio(z,p,r)
        values.append(v)
    return values


def sum_unit_ratio(z,p,r):
    assert z%r!=1
    return (pow(z,p,r)-1)*pow((z-1)%r,-1,r)%r


def explicit_direct(p,k,r):
    n=p**k
    assert prime(p) and prime(r) and p!=r and band(n,r)==2
    P=1
    while P*r<=n:
        P*=r
    X=nmod_poly([0,1],r)
    H2=X+pow(2,-1,r)*X*X
    normalized=H2**P
    scale=[P%r]
    for i in range(1,n+1):
        j,v=i,P
        while j%r==0:
            j//=r; v//=r
        scale.append(v*pow(j,-1,r)%r)
    assert nmod_poly(scale,r)==normalized
    V=packets(p,k,r)
    for j in range(1,k+1):
        Pj=p**(j-1)
        phi=nmod_poly([int(i%Pj==0) for i in range((p-1)*Pj+1)],r)
        val=int(phi.resultant(normalized))
        expected=V[j-1]*pow(2,-((p-1)*Pj),r)%r
        assert val==expected


def control(p,k,aux,n0):
    n=p**k
    assert n==n0 and prime(p) and q3(n) and k%2==0 and p>max(aux)
    assert all(band(n,l)==1 for l in (2,3,5,7))
    d=constants(k)
    assert p%lcm(*(r-1 for r in aux))==3
    for i,r in enumerate(aux):
        assert prime(r) and r%3==2 and band(n,r)==2
        assert all(gcd(r,f)==1 for f in d)
        v=packets(p,k,r)
        assert v==[a%r for a in d]
        assert prod(v)%r==(pow(2,n,r)+1)*pow(3,-1,r)%r
        row=tuple(chi(x,r) for x in v)
        assert row==tuple(-1 if i==j else 1 for j in range(k))
        assert chi(3*(pow(2,n,r)+1),r)==-1
        print("actual packet row",p,k,r,row,flush=True)
    print("strict Q3 rank",k,"n",n,"all bands through 7 monomial",flush=True)


if __name__=="__main__":
    constants(5)
    explicit_direct(7,2,17)
    explicit_direct(13,2,67)
    explicit_direct(3,4,29)
    control(7283,2,(29,11),53042089)
    control(1239224462083,4,(4973,83,2663,1571),
            2358304669685609995057268443766338472724157834321)
