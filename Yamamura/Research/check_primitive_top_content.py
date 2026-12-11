"""Exact top-packet quadratic content (real and imaginary), adapting #663."""
from math import lcm
from resource import RUSAGE_SELF, getrusage
from time import monotonic

from flint import fmpz_poly, nmod_poly
from sympy import isprime, primitive_root


def fold(A,d,q):
    c=A.coeffs()
    c += [0]*max(0,d-len(c))
    for j in range(d,len(c)):
        c[j-d]+=c[j]
    t=d//q
    for j in range(d-t,d):
        for i in range(j%t,d-t,t):
            c[i]-=c[j]
    return fmpz_poly(c[:d-t])


def act(A,k,d,q):
    c=[0]*d
    for j,v in enumerate(A.coeffs()):
        c[j*k%d]=v
    return fold(fmpz_poly(c),d,q)


def orbit(A,k,m,d,q):
    if m==1:
        return A
    half=m//2
    B=orbit(A,k,half,d,q)
    C=fold(B*act(B,pow(k,half,d),d,q),d,q)
    if m%2:
        C=fold(C*act(A,pow(k,m-1,d),d,q),d,q)
    return C


def projected(q):
    n=q*q; L=lcm(*range(1,n+1))
    coeff=[L]+[L//i for i in range(1,n+1)]
    A=fold(fmpz_poly(coeff),n,q)
    k=(q-1)//2
    B=orbit(A,1+q,k,n,q)
    C=act(fold(B*act(A,pow(1+q,k,n),n,q),n,q),pow(1+q,k,n),n,q)
    # Only the constant coefficient in x over y=x^q survives
    # in the complete kernel norm. Compute the carry there.
    bv,cv=B.coeffs(),C.coeffs()
    Y=fmpz_poly([0,1]); S=fmpz_poly([])
    for i in range(q):
        P=fmpz_poly(bv[i::q])*fmpz_poly(cv[(-i)%q::q])
        S+=P if i==0 else Y*P
    Q=orbit(fold(S,q,q),int(primitive_root(q))**2%q,k,q,q)
    square={i*i%q for i in range(1,q)}
    if q%4==1:
        j=next(j for j in range(1,q-1) if j not in square)
        b=-Q[j]; a=Q[0]+b
        assert all(Q[j]==(0 if j in square else -b) for j in range(1,q-1))
    else:
        a,b=Q[0],Q[1]
        assert all(Q[j]==(b if j in square else 0) for j in range(1,q-1))
    return coeff,(a,b)


def compare(q, c, t, p):
    n=q*q; z=nmod_poly([0,1],p)
    phi=(z**n-1)//(z**q-1)
    A=nmod_poly([int(x%p) for x in c],p)%phi
    k=int(primitive_root(n))**2%n

    def sigma(F,g):
        c=[0]*n
        for i,v in enumerate(F.coeffs()):
            c[i*g%n]=int(v)
        return nmod_poly(c,p)%phi

    def norm(m):
        if m==1:
            return A
        k0=m//2
        B=norm(k0)
        C=B*sigma(B,pow(k,k0,n))%phi
        return C if m%2==0 else C*sigma(A,pow(k,m-1,n))%phi

    square={i*i%q for i in range(1,q)}
    ans=(int(t[0]%p)+int(t[1]%p)*sum((z**(q*i) for i in square),
                                     nmod_poly([],p)))%phi
    assert norm((n-q)//2)==ans


def main():
    for q in (5,7,29,41,59):
        t=monotonic()
        n=q*q; N=1<<(n.bit_length()-1)
        assert isprime(q) and 6*N<=4*n<7*N
        c,ab=projected(q)
        assert ab[0].gcd(ab[1])==1
        for p in (101,1009,65537):
            compare(q,c,ab,p)
        print(q,"top content 1",ab[0].bit_length(),round(monotonic()-t,3),
              "s",getrusage(RUSAGE_SELF).ru_maxrss,"KiB",flush=True)


if __name__=="__main__":
    main()
