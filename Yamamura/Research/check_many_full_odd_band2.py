#!/usr/bin/env python3
"""Compact exact degree with five full odd valuations and five square collisions."""
from fractions import Fraction
from math import gcd,isqrt,lcm,prod

m=212992
ell=76159
odd=[
 (76091,3711718978,42219,38045),
 (76099,263150340,75561,12683),
 (76123,1553365936,59473,4229),
 (76147,2249839260,57530,38073),
 (76163,4103205460,68095,38081)]
paired=[
 (58427,(17459,11753),(26008,35804)),
 (59183,(50685,38088),(58585,28664)),
 (60383,(30017,173),(55349,26870)),
 (61007,(20626,9876),(48206,43227)),
 (62171,(48374,44881),(17550,37921))]

D=344821982978378348066650823065915114835045295
K=23115506004585036346839555093262528961996087260236784426348681295029316916731587639354133195132655
M=106331985291798798993135110990623299273821006944417208101998614133922375681812680001282756333664170
T=854276254257598534722634838077759082384845390168137543843930877064695417399217756531955978830530610688023
EXPS=[
 53950833729631692554068093021343717354925203323452446567724330622783742491874686937920089751242571557863,
 53887712182729116680818225752881679122313534829809743253049236441361096721101260886185075952160845917115,
 53789451181077257579687214481930504273703365252343910186434572124820369651062421338205065072226233668356,
 53739263107780319839642226437236447325965729844674902835676409720016497435709072247557830130671729450146,
 53647243986364121803776513633657187185344501845867042957905271612850308292302151011305846240582627263963,
 52682896607778806331538647852336395402789970780367634161446058199978780448531735985074641344247931399323,
 52682403836600299841111664787312301555261381460746936716099556191497714080552124412471847051292329019088,
 52680925889111827231923948399975418958304988693770565695307463109372948707292762191959012960410029028606,
 52679448490398934377597086699993325676378484330994954110479549639410104501276507726362819389826367882909,
 52678463862611840624261504665993361037920618828921156321653033023878257508154555913284998844030973454395,
 52678709996714892032164861100719537375562331231602526758728766579115355379231436051310600029468625732165,
]

def log_unit(x):
    assert 1<=x<=2
    z=(x-1)/(x+1)
    J=210
    a=sum(2*z**(2*j+1)/(2*j+1) for j in range(J))
    err=2*z**(2*J+1)/((2*J+1)*(1-z*z))
    return a,a+err

def log_integer(p):
    a=p.bit_length()-1
    x,y=log_unit(Fraction(p,2**a));u,v=log_unit(Fraction(2))
    return x+a*u,y+a*v

def ch(a,p):
    u=pow(a%p,(p-1)//2,p)
    assert u in (1,p-1)
    return 1 if u==1 else -1

def first_digit_at(m,p,z):
    P=p*p
    t=0
    for i in range(m,0,-1):
        c=pow(i//p,-1,P) if i%p==0 else p*pow(i,-1,P)
        t=(t*z+c)%P
    t=t*z%P
    assert t%p==0
    return t//p

if __name__=="__main__":
    P=[p for p,*_ in paired]+[p for p,*_ in odd]+[ell]
    assert len(set(P))==len(P) and all(all(p%j for j in range(2,isqrt(p)+1)) for p in P)
    assert M==2*D*prod(P) and gcd(D,prod(P))==1
    assert all(K%p==1 for p in P) and K%D==0 and K%2
    for p in P:
        r=3 if p in [q for q,*_ in paired] else 2
        assert 2*r*p<2*m+1<2*(r+1)*p
    assert 6*2**17<4*m+2<7*2**17
    for p,root,digit,order in odd:
        assert p%8==3 and root==pow(p-2,p,p*p) and D%order==0
        assert root%p==p-2 and pow(root,order,p*p)==1
        assert first_digit_at(m,p,root)==digit and digit
        print("odd full valuation at",p,"stationary root -2; digit",digit)
    for p,(x,y),digits in paired:
        assert all((2*r*r+3*r+6)%p==0 for r in (x,y)) and x!=y
        assert D%((p-1)//2)==0 and pow(x,D,p)==pow(y,D,p)==1
        for i,z in enumerate((x,y)):
            root=pow(z,p,p*p)
            assert pow(root,D,p*p)==1
            assert first_digit_at(m,p,root)==digits[i] and digits[i]
        g1=(1-x)*(1-y)
        assert ch(-g1,p)==1 and ch(digits[0]*digits[1],p)==1
        assert ch(g1,p)==-1
        print("square collision at",p,"Hasse (-,+); digits",digits)
    assert pow(2,D,ell)==1 and ch(2*pow(3,-1,ell),ell)==-1
    assert len(EXPS)==len(P)
    a,b=log_integer(2);rad=Fraction(1,32*m)
    for p,e in zip(P,EXPS):
        c,d=log_integer(p)
        assert -rad<T*a-e*d<=T*b-e*c<rad, p
    # Xstar=(2m+1)2^(T-1): next CRT root has relative displacement
    # <= M/sqrt(Xstar), safely far less than the digit window.
    assert T>1400 and M<2**326 and Fraction(3,2**374)<Fraction(1,16*m)
    v=Fraction(2*m+1,2)
    assert m<v*(1-rad) and v*(1+2*rad)*(1+Fraction(1,16*m))<m+1
    assert Fraction(3,2)*2**17<v<Fraction(7,4)*2**17/(1+Fraction(1,16*m))
    print("one compact exact degree with five odd valuations, five square collisions and outside unit",ell)
