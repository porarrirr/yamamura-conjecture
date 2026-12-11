"""Finite exact checks for the symbolic all-degree primitivity criterion."""
from math import gcd,lcm,isqrt
from fractions import Fraction
from flint import fmpz_poly,nmod_poly
from sympy import primerange,n_order,isprime


def eliminants(s):
    return (3*s**4-3*s**3+7*s*s-5*s+2,
            15*s**5-55*s**4+65*s**3-97*s*s+60*s-12)


def symbolic_controls():
    for s in range(5,101,2):
        D=fmpz_poly([1])
        P=fmpz_poly([1])
        for j in range(s):
            D*=fmpz_poly([s*j,1])
            if j:
                P*=fmpz_poly([-j,1])
        d=[int(D[s-k]) for k in range(5)]
        a=[int(P[s-1-k]) for k in range(5)]
        e=[1,Fraction(s*(s-1),2),Fraction(s*(s-2)*(s-1)*(3*s-1),24),
           Fraction(s*s*(s-3)*(s-2)*(s-1)**2,48),
           Fraction(s*(s-4)*(s-3)*(s-2)*(s-1)*(15*s**3-30*s*s+5*s+2),5760)]
        assert all(d[k]==s**k*e[k] and a[k]==(-1)**k*e[k] for k in range(5))
        z=[-d[k]+a[k]+(d[1]-a[1])*a[k-1] for k in (2,3,4)]
        w=[(s-k+1)*d[k-1]-s*a[k-1] for k in (2,3,4)]
        A,B=eliminants(s)
        assert 576*(z[1]*w[0]-w[1]*z[0])==s**3*(s-2)*(s-1)**3*(s+1)**2*A
        assert 11520*(z[2]*w[0]-w[2]*z[0])==s**4*(s-3)*(s-2)*(s-1)**3*(s+1)**2*B
        E=4485*s**4-38555*s**3+82145*s*s-53233*s+72998
        F=-897*s**3+5319*s*s-2843*s+7289
        assert E*A+F*B==58528
    assert 58528==32*31*59
    assert all(gcd(*eliminants(q))==4 for q in (5,7))


def cyclic(s):
    n=s*s
    L=lcm(*range(1,n+1))
    A=[L]+[0]*(s-1)
    for j in range(1,n+1):
        A[j%s]+=L//j
    # Exact normalized remainders of the two larger consecutive packets.
    C=[L]+[L//j for j in range(1,n+1)]
    C[0]+=C[n]
    assert gcd(*(C[j]-C[n-1] for j in range(n-1)))==1
    assert gcd(*(C[j]-C[n-s+j%s] for j in range(n-s)))==1
    return A


def normalized_ramified(s,p):
    m=s
    while m%p==0:
        m//=p
    n=s*s
    power=p
    while p*power<=n:
        power*=p
    C=[0]*m
    for j in range(1,n+1):
        if j%power==0:
            C[j%m]=(C[j%m]+pow(j//power,-1,p))%p
    assert any(C)


def actual_anchor():
    q=7
    n=q*q
    p=88725463
    assert p%2 and all(p%d for d in range(3,isqrt(p)+1,2))
    assert n_order(p,q)==1 and n_order(p,n)==7
    F=nmod_poly([1]+[pow(j,-1,p) for j in range(1,n+1)],p)
    lower=nmod_poly([1]*q,p)
    upper=nmod_poly([int(i%q==0) for i in range(n-q+1)],p)
    D=F.gcd(lower)
    assert D.degree()==1 and F.gcd(upper)==1
    a=(-int(D[0]))%p
    P=p*p
    z=pow(a,p,P)
    assert pow(z,q,P)==1
    value=(1+sum(pow(z,j,P)*pow(j,-1,P) for j in range(1,n+1)))%P
    assert value%p==0 and value//p!=0
    return p,a,value//p


def main():
    symbolic_controls()
    rows=0
    for s in range(3,102,2):
        C=cyclic(s)
        assert gcd(*(v-C[0] for v in C[1:]))==1
        if s==3:
            assert C==[4060,3510,2079]
        for p in primerange(2,s+1):
            if s%p==0:
                normalized_ramified(s,p)
                rows+=1
    for s,p in [(33,11),(145,29),(75,3),(49,7)]:
        assert isprime(p) and s%p==0
        normalized_ramified(s,p)
        rows+=1
    print("symbolic row families",48,"three-way actual primitive packet sets",50,"ramified source rows",rows)
    print("strict Q3 q=7 isolated above-degree anchor (p, root, divided value)",actual_anchor())


if __name__=="__main__":
    main()
