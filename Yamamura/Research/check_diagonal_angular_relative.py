#!/usr/bin/env python3
"""Independent labelled fields, stationary lifts and exact angular complement."""
from array import array
from collections import Counter
from itertools import product
from math import gcd
import sys

from flint import nmod_poly
from check_diagonal_cubic_dyadic import det, local_label, quartile

N,P,G,F=50936769,67915693,5,793
K=N//3
ROOTS=(41678604,30971853)


def class_proof():
    lq,lr=local_label(13,2),local_label(61,2)
    lab={x:(lq[x%13]+2*lr[x%61])%3 for x in range(1,F) if gcd(x,F)==1}
    assert lq[2]==lr[2]==1 and lab[2]==0 and lab[3]==1
    C=[tuple(x for x in lab if lab[x]==i) for i in range(3)]
    assert [len(c) for c in C]==[240]*3
    T={}
    for i,j in product(range(3),repeat=2):
        coeff=Counter((a+b)%F for a,b in product(C[i],C[j]))
        vals=[]
        for cls in C:
            part=set()
            for a in cls:
                q0=(a-a%13*pow(61,-1,13)*61)%F
                r0=(a-a%61*pow(13,-1,61)*13)%F
                part.add(coeff[a]-coeff[q0]-coeff[r0]+coeff[0])
            assert len(part)==1
            vals.append(part.pop())
        T[i,j]=vals
    def mat(v):
        return [[sum(v[i]*T[i,j][k] for i in range(3))
                 for j in range(3)] for k in range(3)]
    def trace(v):
        m=mat(v)
        return sum(m[i][i] for i in range(3))
    assert det([[trace(T[i,j]) for j in range(3)] for i in range(3)])==F*F
    gamma=(-9,-7,-8)
    assert abs(det(mat(gamma)))==512
    pts=[b for b in product(range(2),repeat=3) if sum(b)%2==1 and
         all((sum(v*x for v,x in zip(u,b))-b[i]*b[j])%2==0 for (i,j),u in T.items())]
    assert sorted(pts)==[(0,0,1),(0,1,0),(1,0,0)]
    plc=[next(b for b in pts if sum(gamma[i]*b[(i+j)%3] for i in range(3))%2==0)
         for j in range(3)]
    assert [(v[0]+v[1])%2 for v in plc]==[0,1,1]
    w=pow(G,(P-1)//F,P)
    et=[sum(pow(w,a,P) for a in c)%P for c in C]
    gam=[sum(gamma[i]*et[(i+j)%3] for i in range(3))%P for j in range(3)]
    assert gam==[15111572,11236353,41567744]
    labels=[]
    chars=[]
    for z in ROOTS:
        b=pow(z,K//F,P)
        j=lab[next(i for i in lab if pow(w,i,P)==b)]
        labels.append(j)
        chars.append([pow(gam[(j+k)%3]*pow(gam[(j+k+1)%3],-1,P)%P,(P-1)//2,P)
                      for k in range(3)])
    assert labels==[0,1]
    assert chars==[[1,P-1,P-1],[P-1,P-1,1]]
    assert quartile(N)
    assert 2*11**7<=N<3*11**7 and N%11
    b=(pow(2,N,11)+1)*pow(3*pow(2,N-1,11),-1,11)%11
    assert b==2 and pow(b,5,11)==10


def lift_evaluate(iv):
    a=b=0
    x,y=ROOTS
    m=P*P
    for j in range(N,0,-1):
        v=iv[j]
        u=v*(2-j*v)%m
        a=(a*x+u)%m
        b=(b*y+u)%m
    return [(a*x+1)%m,(b*y+1)%m]


def fourier_relative_norm(iv):
    w=pow(G,(P-1)//K,P)
    assert pow(w,K,P)==1 and all(pow(w,K//q,P)!=1 for q in [3,13,61])
    half=(K+1)//2
    h=array("I",[0])*K
    buf=[0]*K
    u,du=1,pow(w,half,P)
    v,dv=1,pow(w,-half,P)
    wr=pow(w,-1,P)
    for i in range(K):
        h[i],buf[i]=u,v
        u,du=u*du%P,du*w%P
        v,dv=v*dv%P,dv*wr%P
    kernel=nmod_poly(buf,P)
    del buf

    def transform(r):
        vals=[iv[3*j+r]*h[j]%P for j in range(K)]
        if r==0:
            vals[0]=(vals[0]+1+iv[N])%P
        W=nmod_poly(vals,P)*kernel
        del vals
        result=array("I",[0])*K
        for i in range(K-1):
            result[i]=(int(W[i])+int(W[i+K]))*h[i]%P
        result[K-1]=int(W[K-1])*h[K-1]%P
        return result

    A,B,C=[transform(r) for r in range(3)]
    res=1
    y=1
    for i in range(K):
        if i%3:
            a,b,c=A[i],B[i],C[i]
            res=res*(a*a*a+b*b*b*y+c*c*c*y*y-3*a*b*c*y)%P
        y=y*w%P
    return res


def large():
    iv=array("I",[0,1])
    iv.extend(array("I",[0])*(N-1))
    for j in range(2,N+1):
        iv[j]=P-(P//j)*iv[P%j]%P
    assert lift_evaluate(iv)==[43337472*P,23607830*P]
    print("large stationary digits 43337472 and 23607830 PASS",flush=True)
    if "--lifts-only" in sys.argv:
        return
    r=fourier_relative_norm(iv)
    assert r==54164646 and r==20997877**2%P
    U=r*33108548%P
    assert U==62895789 and U==33669152**2%P
    print("nonsplit complement:",r,"total angular unit:",U,"Euler:",pow(U,(P-1)//2,P))


if __name__=="__main__":
    class_proof()
    print("conductor 793: dyadic contrast, gamma norm, and signed pair PASS")
    if "--large" in sys.argv or "--lifts-only" in sys.argv:
        large()
