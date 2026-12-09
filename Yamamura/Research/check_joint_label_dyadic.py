#!/usr/bin/env python3
"""Exact repeated-mode and ordinary-unit certificates for conductor 127."""
from collections import Counter
from math import comb,gcd
from flint import fmpz_mat, fmpz_mod_poly_ctx, nmod_poly, fq_default_ctx

q=127
f_exponents=(0,1,7)
g=3
REAL=9
COMPLEX=18


def cosets(m):
    assert all(pow(g,(q-1)//p,q)!=1 for p in (2,3,7))
    return [[pow(g,j,q) for j in range(i,q-1,m)] for i in range(m)]


def local_root(k):
    R=fmpz_mod_poly_ctx(2**k)
    x=R([0,1])
    F=R([int(j in f_exponents) for j in range(8)])
    u=2**(k-1)
    z=pow(x,u*pow(u,-1,q),F) # 2^7-1=q
    assert pow(z,q,F)==1 and z!=1
    return R,z,F


def period_norm(m):
    C=cosets(m)
    M=[]
    for j,T in enumerate(C):
        cnt=[0]*q
        for u in C[0]:
            for v in T:
                cnt[(u+v)%q]+=1
        M.append([cnt[S[0]]-cnt[0] for S in C])
    return int(fmpz_mat(M).det())


def gamma_bits():
    R,z,F=local_root(12)
    d=[];r=[]
    for C in cosets(COMPLEX):
        U=sum((pow(z,j,F) for j in C),R([]))
        assert U.degree()<=0
        s=int(U[0])
        assert s
        k=(s&-s).bit_length()-1
        d.append(k)
        r.append(((s//2**k-1)//2)%2)
    assert d==[6,1,1,0,0,4,0,0,0,0,0,2,0,1,2,2,1,0]
    assert r==[0,1,1,1,1,1,1,1,0,0,0,1,1,0,0,0,1,0]
    assert period_norm(COMPLEX)==2**sum(d)==2**20
    return [e%2 for e in d],r


def unit_bits():
    R,z,F=local_root(2)
    b=[]
    for C in cosets(REAL):
        U=R([1])
        for r in C:
            if r<q-r:
                U=U*(1+pow(z,r,F)+pow(z,q-r,F))%F
        assert U.degree()<=0 and int(U[0])%2==1
        b.append((int(U[0])-1)//2)
    assert b==[0,1,0,1,1,1,1,0,0]
    return b


def alpha_bits():
    R,z,F=local_root(3)
    pw=[pow(z,j,F) for j in range(q)]
    out=[]
    for C in cosets(COMPLEX):
        # Higher q-conductor layers contribute 5 in total.
        U=R([5])
        for j in C:
            U=U*(1+2*(pw[-2*j%q]+3*pw[2*j%q])+
                 4*(pw[-3*j%q]+pw[-j%q]+pw[j]))%F
        assert U.degree()<=0 and int(U[0])%2==1
        out.append(int(U[0]))
    assert out==[3,7,5,5,3,1,3,7,5,3,3,5,1,7,5,3,3,1]
    u=[((x-1)//2)%2 for x in out]
    v=[((x*x-1)//8)%2 for x in out]
    assert u[:REAL]==u[REAL:]
    return u,v


def joint_signal():
    x=nmod_poly([0,1],2)
    D=x**COMPLEX-1
    f=x**6+x**3+1
    assert f.factor()[1]==[(f,1)]
    assert pow(x,9,f)==1 and pow(x,3,f)!=1
    a,r=gamma_bits()
    u,v=alpha_bits()
    pb=nmod_poly(unit_bits(),2)
    P=lambda arr:nmod_poly(arr,2)
    rev=lambda arr:[arr[-i%COMPLEX] for i in range(COMPLEX)]
    Sv=(P(a)*P(rev(v))+P(r)*P(rev(u)))%D
    assert Sv==1+x**6+x**15+x**17
    assert Sv%f!=0 and P(a)%f!=0 and pb%f!=0 and Sv%(x+1)**2==0
    unit=unit_bits()
    assert P(unit+unit)*P(rev(u))%D==0
    print("joint dyadic signal",Sv,"mod f²",Sv%(f*f),flush=True)
    return x,f,Sv


def candidates(x,f,S):
    D=f*f
    B=set()
    base=Counter()
    for i in range(COMPLEX):
        for j in range(i+1,COMPLEX):
            col=(x**(-i%COMPLEX)+x**(-j%COMPLEX))%D
            if j-i==REAL:
                assert col%f==0
                continue
            h,v,_=col.xgcd(D)
            assert h==1
            b=(S*v)%D
            assert b%f!=0 and (b*col)%D==S%D
            B.add(tuple(map(int,b.coeffs())))
            base[tuple(map(int,(b%f).coeffs()))]+=1
    assert len(B)==comb(18,2)-9==144
    assert len(base)==comb(9,2)==36 and set(base.values())=={4}
    unseen=set(B)
    nums=[]
    while unseen:
        b=nmod_poly(list(next(iter(unseen))),2)
        O={tuple(map(int,((x**i*b)%D).coeffs())) for i in range(18)}
        assert len(O)==18 and O<=unseen
        unseen-=O
        nums.append(len(O))
    assert len(nums)==8
    print("single two-label collision:",len(B),"gamma functionals,",
          len(base),"first-layer choices with four lifts each;",
          len(nums),"full conjugacy classes after the unit screen",flush=True)


def mixed_crt(root):
    """Independent exact CRT orbit norms at q*r and q*r², modulo 8."""
    C=cosets(COMPLEX)
    degrees={3:(14,42),5:(28,140)}
    for b,deg in enumerate(degrees[root],1):
        k=root**b
        F0=fq_default_ctx(2,deg,"Z")
        R=fmpz_mod_poly_ctx(8);X=R([0,1])
        F=R([int(c) for c in F0.modulus().coeffs()])
        z=pow(X,((2**deg-1)//q)*4*pow(4,-1,q),F)
        w=pow(X,((2**deg-1)//k)*4*pow(4,-1,k),F)
        assert z!=1 and pow(z,q,F)==1
        assert pow(w,k,F)==1 and pow(w,k//root,F)!=1
        zp=[pow(z,j,F) for j in range(q)]
        wp=[pow(w,j,F) for j in range(k)]
        def word(t,y):
            return (1+2*(zp[-2*t%q]*wp[-2*y%k]+3*zp[2*t%q]*wp[2*y%k])+
                    4*(zp[-3*t%q]*wp[-3*y%k]+zp[-t%q]*wp[-y%k]+zp[t%q]*wp[y%k]))%F
        for I in C:
            B=R([1]);M=R([1])
            for i in I:
                t=i*pow(k,-1,q)%q
                B=(B*word(t,0))%F
                for j in range(1,k):
                    if gcd(j,k)==1:
                        M=(M*word(t,j*pow(q,-1,k)%k))%F
            correction=R([1])
            if root==3:
                eta=sum((zp[-i*pow(3**(b-1),-1,q)%q] for i in I),R([]))
                correction+=4*eta
            if b==1:
                assert M*B%F==5*correction%F
            else:
                assert M==correction%F


def mixed_127_5():
    assert pow(g,87,q)==5 and 87%COMPLEX==15
    mixed_crt(5)
    x,f,S=joint_signal()
    Scom=(S*(1+x**3))%(x**COMPLEX-1)
    assert Scom%f!=0 and Scom%(x*x+x+1)==0
    a,r=gamma_bits();u,v=alpha_bits()
    u=[(u[j]+u[(j+3)%18])%2 for j in range(18)]
    v=[(v[j]+v[(j+3)%18])%2 for j in range(18)]
    rev=lambda a:[a[-j%18] for j in range(18)]
    P=lambda a:nmod_poly(a,2)
    assert (P(a)*P(rev(v))+P(r)*P(rev(u)))%(x**18-1)==Scom
    print("mixed joint conductor 127*5 mod f²",Scom%(f*f),flush=True)


if __name__=="__main__":
    x,f,S=joint_signal()
    candidates(x,f,S)
    mixed_127_5()
    mixed_crt(3)
    a,r=gamma_bits();u,v=alpha_bits()
    R,z,F=local_root(3)
    eta=[]
    for I in cosets(18):
        E=sum((pow(z,-i%q,F) for i in I),R([]))
        assert E.degree()<=0
        eta.append(int(E[0])%2)
    P=lambda a:nmod_poly(a,2)
    rev=lambda a:[a[-j%18] for j in range(18)]
    modified=(P(a)*P(rev([(b+c)%2 for b,c in zip(v,eta)]))+P(r)*P(rev(u)))%(x**18-1)
    assert modified%f==1
    split=(modified*(1+x**17))%(f*f)
    assert split==x**9+x**7+x**5+x**4+x**2+x
    print("joint 3-layer corrected word mod f²",split,flush=True)
