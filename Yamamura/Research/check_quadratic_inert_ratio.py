#!/usr/bin/env python3
"""Exact checks for the q≡3 (mod 4) inert ratio and full 17-adic branch."""
from math import lcm, prod
from flint import fmpz_mod_poly_ctx, fmpz_poly, nmod_poly
from sympy import factorint, isprime

KNOWN_RESULTANT_FACTORS = {
    3: {2:4, 5:1, 11:1},
    4: {3:2, 5:4, 7:3},
    5: {2:4, 3:4, 11:2, 17:2, 19:2, 47:1, 137:1},
    6: {2:8, 3:3, 5:2, 7:6, 19:2, 37:3},
    7: {2:20, 3:8, 5:4, 11:3, 17:2, 29:1, 47:2, 13127:2},
    8: {3:11, 5:6, 7:2, 13:3, 41:3, 761:1, 1827395993:2},
    9: {2:6, 5:8, 7:4, 1879:1, 7129:1, 1397960226850577147:2},
    10: {2:14, 3:4, 7:6, 11:10, 61:1, 191:2, 673:2, 1627:3, 750718039:2},
}

def char(z,p):
    y=pow(int(z)%p,(p-1)//2,p)
    assert y in (1,p-1)
    return 1 if y==1 else -1

def bands_1_to_10():
    possible=[]
    quadratic_orders=[]
    for b,known in KNOWN_RESULTANT_FACTORS.items():
        L=lcm(*range(1,b+1))
        a=[L//i for i in range(1,b+1)]
        R=fmpz_poly(a).resultant(fmpz_poly(a[::-1]))
        assert all(p<2**64 and isprime(p) for p in known)
        assert abs(int(R))==prod(p**k for p,k in known.items())
        for p in sorted(known):
            if p<=b or p%4!=1:
                continue
            x=nmod_poly([0,1],p)
            gg=nmod_poly(a,p).gcd(nmod_poly(a[::-1],p))
            for f,_ in gg.factor()[1]:
                d=f.degree()
                if d%4!=2 or x.pow_mod(p**(d//2)+1,f)!=1:
                    continue
                # All the eligible factors in this range happen to be quadratic.
                assert d==2
                order=p+1
                factors=dict(factorint(order))
                assert all(q<2**64 and isprime(q) for q in factors)
                assert order==prod(q**k for q,k in factors.items())
                for q in factors:
                    while order%q==0 and x.pow_mod(order//q,f)==1:
                        order//=q
                assert x.pow_mod(order,f)==1
                quadratic_orders.append((b,p,order))
                for q in factors:
                    if q%4!=3 or pow(p,(q-1)//2,q)!=q-1:
                        continue
                    m=order
                    while m%q==0:
                        m//=q
                    if m==1 and order!=1:
                        possible.append((b,p,q,order))
    assert possible==[(7,17,3,9)]
    print('all eligible quadratic orders in bands 3..10:',quadratic_orders)
    print('only inert odd prime-power order in bands 1..10:',possible)

def monic_a(p,b):
    a=nmod_poly([0]+[pow(j,-1,p) for j in range(1,b+1)],p)
    lm=int(a.leading_coefficient())
    return a*pow(lm,-1,p),lm

def regular_norm(n,p,b,g,period):
    # Compute the full noncontact norm using only a small quotient.
    x=nmod_poly([0,1],p)
    a,lm=monic_a(p,b)
    M=(x-1)*g*a
    for f,j in M.factor()[1]:
        if f==x:
            assert min(n,period+n%period)>=j
        else:
            assert j<=p
            local_period=(p**f.degree()-1)*(p if j>1 else 1)
            assert period%local_period==0
    r=x.pow_mod(period+n%period,M)-1
    h,remainder=divmod(r,(x-1)*g)
    assert not remainder
    size=n-1-g.degree()
    return ((-1)**(a.degree()*size%2) * pow(lm,size,p)*int(a.resultant(h)))%p

def p17_branch():
    p=17;x=nmod_poly([0,1],p)
    critical=nmod_poly([1]*27,p)
    g=nmod_poly([1,4,1],p)
    b9=nmod_poly([1]+[pow(j,-1,p) for j in range(1,10)],p)
    assert b9.gcd(nmod_poly([1]*9,p))==1
    one=nmod_poly([1],p)
    for b in range(1,17):
        a,_=monic_a(p,b)
        assert a.gcd(critical)==(g if b==7 else one)
    assert char(4**2-4,p)==-1  # nonsquare quadratic discriminant
    F=fmpz_mod_poly_ctx(289);z=F([0,1]);lift=F([1,157,1])
    assert z.pow_mod(9,lift)==1 and x.pow_mod(3,g)!=1
    w=F([132,288]); assert w*z%lift==1
    s=F([]); v=F([1]); table=[]
    for j in range(1,136):
        v=(v*w)%lift
        c=pow(j//p,-1,p*p) if j%p==0 else p*pow(j,-1,p)
        s=(s+c*v)%lift
        if j>=119:
            assert all(int(t)%p==0 for t in s.coeffs())
            u=nmod_poly([int(t)//p for t in s.coeffs()],p)
            table.append(int(g.resultant(u)))
            if j==130:
                assert u==nmod_poly([13,9],p)
    assert table==[10,10,8,15,13,12,15,10,14,9,15,3,5,7,4,16,9]
    assert all(table)
    assert [pow(9,e,4896) for e in range(1,9)]==[9,81,729,1665,297,2673,4473,1089]
    assert pow(9,9,4896)==9
    regular=[regular_norm(9**e,p,7,g,4896) for e in range(1,9)]
    assert regular==[11,3,6,14]*2 and all(char(v,p)==-1 for v in regular)
    print('p17 all 16 first bands; only band 7 with two order-nine contacts')
    print('all 17 second digits:',table,'eight regular units:',regular)
    return g

def anchor(g):
    n=9**322
    assert 6*2**1020<4*n<7*2**1020
    assert 130*17**248<n<131*17**248
    assert 3*7**363<n<4*7**363
    assert n%4896==81 and n%336==177
    # Independent anchor evaluation by Horner, not the table iteration.
    p=17;F=fmpz_mod_poly_ctx(289);x=F([0,1]);G=F([1,157,1])
    z=x.pow_mod(pow(17,-1,n),G);B=F([])
    for j in range(130,0,-1):
        cj=pow(j//17,-1,289) if j%17==0 else 17*pow(j,-1,17)
        B=(B*z+cj)%G
    B=(B*z)%G
    assert B==F([221,153])
    a,b=map(int,B.coeffs())
    contact=(a//17)**2-4*(a//17)*(b//17)+(b//17)**2
    regular=regular_norm(n,17,7,g,4896)
    assert (contact%17,regular,contact*regular%17)==(3,3,9)
    assert (char(-1,17)*(-char(contact,17)),char(contact,17))==(1,-1)
    h,_=monic_a(7,3)
    t=nmod_poly([0,1],7)
    assert h.gcd(t.pow_mod(n,h)-1)==nmod_poly([1],7)
    seven=regular_norm(n,7,3,nmod_poly([1],7),336)
    assert seven==5 and char(seven,7)==-1
    assert pow(9,1,336)==9 and pow(9,7,336)==9
    print('n=9^322: p17 contact/regular/total=3/3/9, signs=(+,-); p7 unit=5')

if __name__=='__main__':
    bands_1_to_10()
    anchor(p17_branch())
