"""Two actual order-q² roots in pure q-power Q3 towers, with exact sign."""
from fractions import Fraction
from functools import lru_cache
from math import lcm
from time import monotonic

from flint import nmod_poly
from sympy import isprime, n_order

Q = 79
P = 37447
R = 31
XS = (32850, 21813)
BAND, CHILD = 5, 17393
A0 = 528
A1 = 5620138369233828


@lru_cache(None)
def log_base_interval(t):
    """Rational atanh series with its exact geometric tail enclosure."""
    assert 1 <= t <= 2
    w = (t-1)/(t+1)
    S = 0
    w2 = w*w
    power = w
    for j in range(64):
        S += 2*power/(2*j+1)
        power *= w2
    return S, S+2*power/(129*(1-w2))


@lru_cache(None)
def log_interval(t):
    t=Fraction(t)
    assert t>=1
    k=(t.numerator//t.denominator).bit_length()-1
    s,u=log_base_interval(Fraction(2))
    a,b=log_base_interval(t/(2**k))
    return k*s+a,k*u+b


def floor_power_log(a, p):
    l,u=log_interval(Q)
    c,d=log_interval(p)
    lo,hi=2*a*l/d,2*a*u/c
    v=lo.numerator//lo.denominator
    assert v==hi.numerator//hi.denominator
    return v


def ratio_between(a,p,e,left,right):
    l,u=log_interval(Q)
    c,d=log_interval(p)
    _,b=log_interval(left)
    f,_=log_interval(right)
    assert b<2*a*l-e*d and 2*a*u-e*c<f


def polynomial(p,b):
    return nmod_poly([0]+[pow(j,-1,p) for j in range(1,b+1)],p)


def residue(n,p,b):
    X=nmod_poly([0,1],p)
    H=polynomial(p,b)
    S=(pow(X,n,H*(X-1))-1)//(X-1)
    return int(H.resultant(S))


def square_side(n,p,b,c):
    X=nmod_poly([0,1],p)
    H=polynomial(p,b)
    D=(X-XS[0])*(X-XS[1])
    S=(pow(X,n,H*D*(X-1))-1)//(X-1)
    assert S.gcd(H)==D
    regular=int(H.resultant(S//D))
    W=H//(X*D)
    assert W.degree()==2 and len(W.factor()[1])==1 and W.factor()[1][0][0].degree()==2
    t=(X-1)*D % W
    g,inverse,_=t.xgcd(W)
    assert g==1 and (inverse*t)%W==1
    value=((pow(X,n,W)-1)*inverse)%W
    norm=int(W.resultant(value))*pow(int(W[W.degree()]),-value.degree(),p)%p
    # Check against the direct regular resultant, not only a final sign.
    compressed=-(XS[0]-1)*(XS[1]-1)*norm % p
    assert pow(regular,(p-1)//2,p)==pow(compressed,(p-1)//2,p)

    digits=[]
    m=p*p
    for x in XS:
        w=pow(x,p,m)
        assert pow(w,p,m)==w and pow(w,Q*Q,m)==1 and pow(w,Q,m)!=1
        A=sum(pow(x,i,p)*pow(i,-1,p) for i in range(1,p))%p
        B=sum(pow(x,i,p)*pow(i,-1,p) for i in range(1,c+1))%p
        C=sum(pow(x,i,p) for i in range(b))%p
        v=(sum(pow(w,i,m)*pow(i,-1,m) for i in range(1,b+1))
                +p*(C*A+pow(x,b,p)*B))%m
        # Independent literal p^{e-1}-layer reduction. We need no giant F_n.
        pw=1
        direct=0
        for i in range(1,b*p+c+1):
            pw=pw*w%m
            direct=(direct+pw*(p*pow(i,-1,p) if i%p else pow(i//p,-1,m)))%m
        assert v==direct and v%p==0 and v!=0
        digits.append(v//p)
    total=regular*digits[0]*digits[1]%p
    return regular,digits,total


def main():
    start=monotonic()
    assert all(isprime(p) for p in (P,R,Q))
    assert P==6*Q*Q+1 and P%8==7 and pow(Q,(P-1)//2,P)==P-1
    G=729
    assert pow(G,Q*Q,P)==1 and pow(G,Q,P)!=1
    assert [pow(G,i,P) for i in (1903,2055)]==list(XS)
    assert [pow(i%Q,(Q-1)//2,Q) for i in (1903,2055)]==[Q-1,1]
    assert (P-1)//(Q*Q)%Q

    for a,c,wd,ws in ((146,10948,[33905,26837],P-1),
                     (528,17393,[7391,6937],1)):
        n=Q**(2*a)
        E=floor_power_log(a,P)
        J=floor_power_log(a,2)
        ratio_between(a,2,J,Fraction(3,2),Fraction(7,4))
        ratio_between(a,P,E-1,BAND*P+c,BAND*P+c+1)
        regular,digits,unit=square_side(n,P,BAND,c)
        assert digits==wd and pow(unit,(P-1)//2,P)==ws
        print("actual",a,J,E,c,regular,digits,unit,ws,flush=True)

    n=Q**(2*A0)
    er=floor_power_log(A0,R)
    ratio_between(A0,R,er,9,10)
    assert residue(n,R,9)==21 and pow(21,(R-1)//2,R)==R-1
    print("independent witness",R,er,9,21)

    H=polynomial(R,9)
    # All nonzero factors are squarefree; exclude x=1 since otherwise
    # one would also need to retain n modulo R for the geometric sum.
    assert H(1)!=0
    L=lcm(*(R**f.degree()-1 for f,m in H.factor()[1] if f(0)!=0 and m==1))
    assert all(m==1 for f,m in H.factor()[1])
    assert L==917055360
    M=lcm((P*P-1)//(Q*Q),L)
    T=int(n_order(Q*Q,M))
    assert M==4292736140160 and T==9900
    assert (A1-A0)%T==0 and A1>A0
    assert pow(Q,2*A0,P*P-1)==pow(Q,2*A1,P*P-1)
    assert pow(Q,2*A0,L)==pow(Q,2*A1,L)
    E,Er,J=(floor_power_log(A1,p) for p in (P,R,2))
    assert (E,Er,J)==(4663876814502559,14302267344469063,70856240108135326)
    ratio_between(A1,P,E-1,BAND*P+CHILD,BAND*P+CHILD+1)
    ratio_between(A1,R,Er,9,10)
    ratio_between(A1,2,J,Fraction(3,2),Fraction(7,4))
    print("large actual exponent",A1,"period",T,"digits",E,Er,J,
          "both p classes carried by exact inequalities",round(monotonic()-start,3),"s")


if __name__=="__main__":
    main()
