#!/usr/bin/env python3
"""Exact row-saturation eliminants for the lower conductor in n=q^2."""
from math import gcd,lcm
from flint import nmod_poly
from sympy import Symbol, Poly, expand, factor, summation, resultant, primerange, n_order

def symbolic_certificate():
    q=Symbol('q'); s=Symbol('s'); j=Symbol('j',integer=True)
    ps=[0]+[factor(summation(j**m,(j,0,q-1))) for m in range(1,6)]
    D=[1]; H=[1]
    for k in range(1,6):
        D.append(factor(-sum(D[k-i]*(-1)**i*ps[i] for i in range(1,k+1))/k))
        H.append(factor(-sum(H[k-i]*ps[i]/q**i for i in range(1,k+1))/k))
    c=q-s*(D[1]-H[1])
    E={k:factor((q-k+1)*D[k-1]-s*D[k]+s*H[k]-c*H[k-1]) for k in (2,3,4,5)}
    F=3*q**4-3*q**3+7*q**2-5*q+2
    G=15*q**5-55*q**4+65*q**3-97*q**2+60*q-12
    J=27*q**8-162*q**7+309*q**6-380*q**5+381*q**4-214*q**3+15*q**2-4*q-4
    C=(q-2)*(q-1)**3*(q+1)**2
    target={3:-C*F/(576*q),4:-C*(q-3)*G/(11520*q),
            5:-C*(q-3)*(q-4)*J/(138240*q**3)}
    for k in (3,4,5):
        assert factor(resultant(E[2],E[k],s)-target[k])==0
    A=4485*q**4-38555*q**3+82145*q**2-53233*q+72998
    B=-897*q**3+5319*q**2-2843*q+7289
    A1=-4361013*q**7+24417936*q**6-39282387*q**5+41386474*q**4-39905751*q**3+14463168*q**2+7807559*q+2732478
    B1=484557*q**3-290319*q**2+921047*q-432865
    assert expand(A*F+B*G)==58528
    assert expand(A1*F+B1*J)==7196416
    assert -93939*58528+764*7196416==32
    # Independent expansion of the exact low coefficients at three integer q.
    t=Symbol('t')
    for q0 in (5,7,13):
        a=Poly(1,t); b=Poly(1,t)
        for i in range(q0):
            a*=Poly(t+i,t)
            if i:
                b*=Poly(q0*t-i,t)
        b=b.monic()
        for k in range(6):
            assert a.nth(q0-k)==get(D[k],q,q0)
            assert b.nth(q0-1-k)==get(H[k],q,q0)
    print('moment expansion, 3 eliminants, Bezout constants and independent coefficient rows: PASS')

def get(x,q,v):
    return x.subs(q,v) if hasattr(x,'subs') else x

def controls():
    q=3;n=9;L=lcm(*range(1,n+1))
    a=[L,0,0]
    for k in range(1,n+1):a[k%q]+=L//k
    assert a==[4060,3510,2079] and gcd(a[1]-a[0],a[2]-a[0])==1
    # Replay the literal above-degree stationary gcd and the Cauchy samples.
    rows=full=half=0; partial=[]
    for q in (3,5,7,11,13,17,19,23,29,31,41,59,79,83):
        n=q*q
        for p in primerange(n+1,n+421):
            f=int(n_order(p,q))
            if f not in (q-1,(q-1)//2):
                continue
            a=[0]*q
            a[0]=1
            for k in range(1,n+1): a[k%q]=(a[k%q]+pow(k,-1,p))%p
            G=nmod_poly([1]*q,p)
            z=nmod_poly(a,p).gcd(G).degree()
            if q>=5: assert len(set(a[1:]))>1
            assert z<q-1 and z%f==0
            if f==q-1:
                assert z==0;full+=1
            else:
                assert z in (0,f);half+=1
            if z:
                partial.append((q,p,f,z))
            rows+=1
    print('actual above-degree controls:',rows,'full:',full,'half:',half,'nonzero:',partial)

if __name__=='__main__':
    symbolic_certificate()
    controls()
