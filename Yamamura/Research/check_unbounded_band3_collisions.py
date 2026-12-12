#!/usr/bin/env python3
"""Exact five-prime seed for the Band-3 recurrence construction."""
from math import gcd,isqrt,lcm,prod
from fractions import Fraction
from sympy import factorint

m=212992
ell=76159
rows=[
 (58427,(17459,11753),(26008,35804),55688,39333),
 (59183,(50685,38088),(58585,28664),33232,21998),
 (60383,(30017,173),(55349,26870),50890,54723),
 (61007,(20626,9876),(48206,43227),30464,45670),
 (62171,(48374,44881),(17550,37921),27229,35166)]
D=942306658779678345332518185
K=33849415182659563942380297253261984097454622076101381695
M=113667487485541052526541899166598565368867409750802102530

def prime(p):
    return p%2 and all(p%j for j in range(3,isqrt(p)+1,2))

def char(a,p):
    u=pow(a%p,(p-1)//2,p)
    assert u in (1,p-1)
    return 1 if u==1 else -1

def exact_depths(p,x,y):
    mod=p*p
    t,u=[pow(i,p,mod) for i in (x,y)]
    assert (t%p,u%p)==(x,y) and pow(t,p,mod)==t and pow(u,p,mod)==u
    a,b=0,0
    for i in range(m,0,-1):
        c=pow(i//p,-1,mod) if i%p==0 else p*pow(i,-1,mod)
        a=(a*t+c)%mod;b=(b*u+c)%mod
    a=a*t%mod;b=b*u%mod
    assert a and b and a%p==b%p==0
    return a//p,b//p

# Compact exact five-site degree: Nstar=(2*m+1) 2**(T-1);
# s is the least root in K mod M strictly above sqrt(Nstar).
T=3596574045186763937892992768355339597327950890675859225
EXPS=(
 227137494857336485386514431611470843027359666217154830,
 226871747897672794054854471065902368606514637974552169,
 226458060912422042815431376220739080447455188186853458,
 226246764951779236927282972805057474069439696906952700,
 225859356801199188637748381538864279503943291106575234,
 221781748191931653419813913883260734656748416139899236,
)

def log1_2_interval(x):
    assert 1<=x<=2
    z=(x-1)/(x+1)
    J=110
    r=sum(2*z**(2*j+1)/(2*j+1) for j in range(J))
    tail=2*z**(2*J+1)/((2*J+1)*(1-z*z))
    return r,r+tail

def integer_log_interval(n):
    a=n.bit_length()-1
    b,c=log1_2_interval(Fraction(n,2**a))
    d,e=log1_2_interval(Fraction(2))
    return a*d+b,a*e+c

def concise_return(ps):
    d,e=integer_log_interval(2)
    rad=Fraction(1,32*m)
    for p,i in zip(ps,EXPS):
        a,b=integer_log_interval(p)
        assert -rad < T*d-i*b <= T*e-i*a < rad
    # The total relative CRT rounding error is <= 2u+u²,
    # where u=M/sqrt(Nstar); the following conservative bound suffices.
    assert T>1000 and M<2**188 and Fraction(3,2**312)<Fraction(1,16*m)
    s0=Fraction(2*m+1,2)
    assert m<s0*(1-rad)
    assert s0*(1+2*rad)*(1+Fraction(1,16*m))<m+1
    assert 2*ell<m<m+1<3*ell
    assert Fraction(3,2)*2**17<s0<(Fraction(7,4)*2**17)/(1+Fraction(1,16*m))
    print("exact compressed five-site degree: dyadic return exponent",T)

if __name__=="__main__":
    assert 6*2**17<4*m+2<7*2**17 and K%2 and K%D==0
    ps=[p for p,*_ in rows]+[ell]
    assert M==2*D*prod(ps) and gcd(D,prod(ps))==1 and all(K%p==1 for p in ps)
    assert gcd((58427-1)//2,227985784010710)==1
    assert max(ps)<2*min(ps) and all(prime(p) for p in ps)
    assert ell%24==7 and 4*ell<2*m+1<6*ell
    assert pow(2,D,ell)==1 and char(2*pow(3,-1,ell),ell)==-1
    orders=[]
    for p,(x,y),digits,regular,singular in rows:
        assert p%4==3 and char(22,p)==-1 and 6*p<2*m+1<8*p
        assert x!=y and all((2*r*r+3*r+6)%p==0 for r in (x,y))
        assert x*y%p==3 and (1-x)*(1-y)%p==11*pow(2,-1,p)%p
        o=(p-1)//2
        for r in (x,y):
            assert pow(r,o,p)==1 and all(pow(r,o//q,p)!=1 for q in factorint(o))
            orders.append(o)
        assert exact_depths(p,x,y)==digits
        # The square leading-coefficient factor is omitted, leaving the
        # displayed unit representative under n≡1 mod p.
        assert pow(-x*x*y*y*(1-x)*(1-y)*(x-y)**2,-1,p)==regular
        assert digits[0]*digits[1]%p==singular
        assert char(regular*singular,p)==1 and char(-singular,p)==-1
        assert char(-singular,p)*char((1-x)*(1-y),p)==1
        print(p,(x,y),digits,"unit square; Hasse (-,+)")
    assert lcm(*orders,38079)==D and pow(2,38079,ell)==1
    concise_return(ps)
    print("five marked sites with product (-,+), outside Band-2 nonresidue at",ell)
