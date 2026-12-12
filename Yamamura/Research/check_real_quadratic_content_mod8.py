#!/usr/bin/env python3
"""Exact content / mod-8 controls for the real quadratic period gate."""
from math import lcm
from flint import fmpz, fmpz_poly, nmod_poly
from sympy import isprime, primitive_root
from check_q79_relative_base import Packet, folded, relative_constant_channel

def quadratic(n,q,d,L,g):
    P=Packet(d); A=P.reduce(folded(n,d,L))
    while d>q:
        A,_=relative_constant_channel(P,(A,fmpz_poly()),q)
        d//=q; P=Packet(d)
    assert d==q
    A,_=P.orbit((A,fmpz_poly()),pow(g,2,q),(q-1)//2)
    C=A.coeffs()+[0]*(q-A.length())
    C=[c-C[0] for c in C]
    assert all(C[j]==C[1 if pow(j,(q-1)//2,q)==1 else g] for j in range(1,q))
    return -C[g],C[1]-C[g]

def q3(q):
    assert q%4==1 and isprime(q)
    n=q*q; k=n.bit_length()-1
    assert 6*(1<<k)<4*n<7*(1<<k)
    g=int(primitive_root(q)); L=lcm(*range(1,n+1)); t=(1-q)//4
    a,b=quadratic(n,q,q,L,g)
    c,d=quadratic(n,q,n,L,g)
    A,B=a*c-t*b*d,a*d+b*c-b*d
    cont=int(A.gcd(B))
    expected=1 if pow(3,(q-1)//2,q)==1 else 5
    assert int(A%8)==expected and int(B%8)==0
    assert cont%2==1 and cont%q!=0
    assert cont=={5:31,29:1,41:1}[q]
    print('q',q,'coordinates max bits',max(A.bit_length(),B.bit_length()),
          'content',cont,'C mod 8',expected,flush=True)
    count=0
    for k in range(2,3000,2):
        p=k*n+1
        if not isprime(p):continue
        r=pow(int(primitive_root(p)),k,p); y=pow(r,q,p)
        eta=sum(pow(y,j,p) for j in range(1,q) if pow(j,(q-1)//2,q)==1)%p
        H=nmod_poly([L%p]+[(L//j)%p for j in range(1,n+1)],p)
        x=r; U=[1,1]
        for j in range(1,n):
            u=j if j%q else j//q
            i=int(pow(u,(q-1)//2,q)!=1)
            U[i]=U[i]*int(H(x))%p; x=x*r%p
        assert x==1 and U==[int((A+B*eta)%p),int((A+B*(-1-eta))%p)]
        print(' split direct',p,U,flush=True)
        count+=1
        if count==2:break
    assert count==2
    leg=pow(cont,(q-1)//2,q)
    decisive=cont%4!=1 or leg!=1 or (q%8==1 and cont%8!=expected)
    print(' content residue mod 8, q-character, decisive',cont%8,leg,decisive,flush=True)
    assert decisive==(q in (5,41))

if __name__=='__main__':
    for q in (5,29,41):
        q3(q)
