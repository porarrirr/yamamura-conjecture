#!/usr/bin/env python3
"""Exact mod-8 norm tower and finite reciprocal-band certificate."""
from math import isqrt, lcm, prod
from flint import fmpz_poly, nmod_poly
from sympy import factorint, isprime


def char(a,q):
    r=pow(int(a)%q,(q-1)//2,q)
    return -1 if r==q-1 else r


def phi(q,j):
    n=q**j
    return nmod_poly([int(i%(n//q)==0) for i in range(n-n//q+1)],8)


def power_sub(a,e,d,P):
    c=[0]*d
    for i,u in enumerate(a):
        if u:
            c[i*e%d]=(c[i*e%d]+int(u))%8
    return nmod_poly(c,8)%P


def direct(q,e):
    n=q**(2*e)
    M=1<<(n.bit_length()-1)
    assert 6*M<4*n<7*M and M%4==0
    residues=((M,1),(M//2,2),(3*M//2,6),
              (M//4,4),(3*M//4,4),(5*M//4,4))
    total=nmod_poly([1],8)
    Q=phi(q,1)
    H=[i for i in range(1,q) if char(i,q)==1]
    for j in range(1,2*e+1):
        dj=q**j
        P=phi(q,j)
        cs=[0]*dj
        for i,u in residues:
            cs[i%dj]=(cs[i%dj]+u)%8
        A=nmod_poly(cs,8)%P
        for l in range(j,1,-1):
            d=q**l
            B=nmod_poly([1],8)
            for k in range(q):
                B=(B*power_sub(A,1+k*d//q,d,P))%P
            assert all(not c or i%q==0 for i,c in enumerate(B))
            Al=[B[q*i] for i in range((d//q)-(d//(q*q)))]
            P=phi(q,l-1)
            A=nmod_poly(Al,8)%P
        B=nmod_poly([1],8)
        for h in H:
            B=(B*power_sub(A,h,q,Q))%Q
        total=(total*B)%Q
    if q==3:
        X=nmod_poly([0,1],8)
        total=(total*X.pow_mod((-2*e*M)%3,Q))%Q
        expected=3
    elif q%4==1:
        expected=1+4*(char(-3,q)==-1)
    else:
        expected=(-1+4*(char(-6,q)==-1))%8
    assert total==expected
    print(f"q={q}, e={e}: exact 2e-packet normalized C mod 8 = {expected}")


def reciprocal_bands():
    factors={
        2:{},3:{2:2},4:{3:1,5:1,7:1},
        5:{2:2,3:2,11:1,17:1,19:1},
        6:{2:4,3:1,5:1,7:2,19:1,37:1},
        7:{2:10,3:3,5:2,17:1,47:1,13127:1},
        8:{3:5,5:3,7:1,13:1,41:1,1827395993:1},
        9:{2:3,5:4,7:2,1397960226850577147:1},
        10:{2:7,3:2,7:3,11:4,191:1,673:1,1627:1,750718039:1},
    }
    exceptional=[]
    for b,ft in factors.items():
        L=lcm(*range(1,b+1))
        H=fmpz_poly([L//j for j in range(1,b+1)])
        R=int(H.resultant(fmpz_poly(list(H)[::-1])))
        s=prod(p**e for p,e in ft.items())
        assert all(p<2**64 and isprime(p) for p in ft)
        assert R==(-1)**(b-1)*int(H(1))*int(H(-1))*s*s
        for p0 in ft:
            p=int(p0)
            if p<=b:
                continue
            X=nmod_poly([0,1],p)
            F=nmod_poly([pow(j,-1,p) for j in range(1,b+1)],p)
            G=F.gcd(nmod_poly(list(F)[::-1],p))
            for f,_ in G.factor()[1]:
                d=f.degree()
                if d%2 or X.pow_mod(p**(d//2)+1,f)!=1:
                    continue
                order=p**(d//2)+1
                fac=factorint(order)
                assert prod(r**v for r,v in fac.items())==order
                assert all(r<2**64 and isprime(r) for r in fac)
                for q,e in fac.items():
                    q=int(q)
                    if q<5 or X.pow_mod(q**e,f)!=1:
                        continue
                    exceptional.append((b,p,q,d))
                    D=q if q%4==1 else -q
                    assert char(D,p)==1
    assert exceptional==[(6,19,5,2)]
    print("Bands 1–10: no inert q-power contact for q>=5; sole even reciprocal exception is split")

    q,p,e=5,19,71
    n=q**(2*e)
    M=1<<(n.bit_length()-1)
    assert 6*M<4*n<7*M
    pe=1
    while pe*p<=n: pe*=p
    assert n//pe==6
    X=nmod_poly([0,1],p)
    F=nmod_poly([pow(j,-1,p) for j in range(1,7)],p)
    g=F.gcd(X.pow_mod(n,F)-1)
    assert g==X**2+15*X+1 and X.pow_mod(q,g)==1
    assert char(5,p)==1
    print("Actual split reciprocal collision: n=5^142, p=19, band 6, same quadratic side")



def actual_cube_eisenstein(E,p,expected):
    n=3**E
    M=1<<(n.bit_length()-1)
    assert 6*M<4*n<7*M and isprime(p)
    pe=p
    while pe*p<=n:pe*=p
    b=n//pe
    P=nmod_poly([0]+[pow(j,-1,p) for j in range(1,b+1)],p)
    X=nmod_poly([0,1],p)
    G=P.gcd(X.pow_mod(n,P)-1)
    if G(1)==0:
        G=G//(X-1)
    assert G.degree()==2
    k=n-1-G.degree()
    lc=int(P.leading_coefficient())
    PM=P*pow(lc,-1,p)
    H,rem=divmod(X.pow_mod(n,(X-1)*G*PM)-1,(X-1)*G)
    assert not rem
    R=int(PM.resultant(H))*pow(lc,k,p)*(-1)**(k*b%2)%p
    units,orients=[],[]
    for f,_ in G.factor()[1]:
        F=nmod_poly(list(map(int,f)),p*p)
        XX=nmod_poly([0,1],p*p)
        z=XX.pow_mod(p**f.degree(),F)
        step=pe//p
        t=nmod_poly([1],p*p)
        ys=z.pow_mod(step,F)
        s=nmod_poly([0],p*p)
        for i in range(1,n//step+1):
            t=t*ys%F
            if i%p:
                s+=p*pow(i,-1,p*p)*t
            else:
                s+=pow(i//p,-1,p*p)*t
        s+=pe
        assert all(int(v)%p==0 for v in s)
        u=nmod_poly([int(v)//p for v in s],p)
        assert u
        units.append(int(f.resultant(u)))
        zj=X%f
        assert zj!=1
        while zj!=1:
            r=zj
            zj=zj.pow_mod(3,f)
        orients.append(r)
    U=R*prod(units)%p
    inert=len(units)==1
    if inert:
        orient="inert"
    elif orients[0]==orients[1]:
        orient="same"
    else:
        assert int(orients[0][0])*int(orients[1][0])%p==1
        orient="opposite"
    content_v=0 if orient=="same" else 1
    first=char(-R,p)*(-1 if inert else 1)
    signs=(first,first*char(G(1),p)) if char(U,p)==1 else None
    actual=(b,orient,content_v,R,U,signs)
    assert actual==expected,actual
    print(f"n=3^{E}, p={p} exact arithmetic: {actual}")



def exact_cube_content():
    q,E=3,8
    n=q**E
    L=lcm(*range(1,n+1))
    coefficients=[L]+[L//i for i in range(1,n+1)]
    def red(A,d):
        step=d//q
        c=[0]*d
        for k,v in enumerate(A):
            if v:
                c[k%d]+=v
        return fmpz_poly([c[i]-c[2*step+i%step] for i in range(2*step)])
    def sub(A,u,d):
        c=[0]*d
        for k,v in enumerate(A):
            if v:
                c[k*u%d]+=v
        return red(c,d)
    C=fmpz_poly([1])
    for j in range(1,E+1):
        d=q**j
        c=[0]*d
        for i,x in enumerate(coefficients):
            c[i%d]+=x
        A=red(c,d)
        for l in range(j,1,-1):
            d=q**l
            B=red(A*sub(A,1+d//q,d),d)
            B=red(B*sub(A,1+2*d//q,d),d)
            assert all(not v or k%q==0 for k,v in enumerate(B))
            A=fmpz_poly([B[q*k] for k in range(d//q-d//(q*q))])
        C=red(C*A,q)
    assert (C[0].bit_length(), C[1].bit_length())==(31009629,31009630)
    assert C[0].gcd(C[1])==1
    print("n=3^8 exact quadratic content is one, giving a second nonsquare proof")


if __name__=="__main__":
    reciprocal_bands()
    for q,e in ((3,4),(5,1),(7,1),(13,2),(29,1),(41,1)):
        direct(q,e)
    actual_cube_eisenstein(56,17,(7,"inert",1,14,7,None))
    actual_cube_eisenstein(90,163,(8,"opposite",1,86,58,(1,-1)))
    actual_cube_eisenstein(114,163,(19,"same",0,35,22,(-1,1)))
    actual_cube_eisenstein(1102,163,(31,"opposite",1,47,77,(-1,1)))
    n,p=3**1102,29
    pe=p
    while pe*p<=n:
        pe*=p
    assert n//pe==6
    X=nmod_poly([0,1],p)
    B=nmod_poly([0]+[pow(j,-1,p) for j in range(1,7)],p)
    assert B.gcd(X.pow_mod(n,B)-1)==1
    c=int(B.leading_coefficient())
    B*=pow(c,-1,p)
    S,rem=divmod(X.pow_mod(n,(X-1)*B)-1,X-1)
    assert not rem
    unit=int(B.resultant(S))*pow(c,n-1,p)%p
    assert unit==2 and char(unit,p)==-1
    print("n=3^1102: independent nonsquare at p=29, band 6 angular unit 2")
    exact_cube_content()
