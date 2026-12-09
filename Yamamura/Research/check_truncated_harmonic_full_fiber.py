#!/usr/bin/env python3
"""Exact checks of incomplete-block Euler transforms; Python 3.13 stdlib."""
from math import prod, isqrt


def prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p)+1))


def trim(a):
    while a and a[-1] == 0:
        a.pop()
    return a


def rem(a,b,p):
    a=trim(a[:]); inv=pow(b[-1],-1,p)
    while a and len(a)>=len(b):
        k=len(a)-len(b); c=a[-1]*inv%p
        for i,v in enumerate(b):
            a[k+i]=(a[k+i]-c*v)%p
        trim(a)
    return a


def gcd(a,b,p):
    while b:
        a,b=b,rem(a,b,p)
    return [x*pow(a[-1],-1,p)%p for x in a] if a else []


def deriv(a,p):
    return trim([i*a[i]%p for i in range(1,len(a))])


def mul(a,b,p):
    if not a or not b:return []
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]=(c[i+j]+x*y)%p
    return trim(c)


def powmod(a,e,g,p):
    b=[1]
    while e:
        if e&1:b=rem(mul(a,b,p),g,p)
        e//=2
        if e:a=rem(mul(a,a,p),g,p)
    return b


def root_order_gcd(a,d,p):
    z=powmod([0,1],d,a,p)
    if not z:z=[0]
    z[0]=(z[0]-1)%p
    return gcd(a,trim(z),p)


def main():
    groups=cases=positive=extra=0; full_positive=[]
    for p in [7,11,17,31,43,61,101]:
        for m in range(1,min(p,42)):
            H=[0]+[pow(j,-1,p) for j in range(1,m+1)]
            for L in range(1,min(p,m+3,11)):
                h,t=divmod(m,L)
                common=[]
                for J,M in [(range(1,t+1),h+1),(range(t+1,L+1),h)]:
                    if not J or not M:continue
                    # All coefficients of every nonzero residue block.
                    B=[pow(prod(L*j+r for r in J),-1,p) for j in range(M)]
                    block=[]
                    for r in J:
                        R=[pow(L*j+r,-1,p) for j in range(M)]
                        assert [B[j]*prod(L*j+s for s in J if s!=r)%p for j in range(M)]==R
                        block=gcd(block,R,p)
                    assert [B[j]*prod(L*j+r for r in J)%p for j in range(M)]==[1]*M
                    # Euler jet vanishing is exactly equivalent to block vanishing;
                    # check using ordinary derivative gcd instead.
                    jet=gcd([],B,p); der=B[:]
                    for k in range(1,len(J)):
                        der=deriv(der,p);jet=gcd(jet,der,p)
                    assert jet==block,(p,m,L,list(J))
                    der=deriv(der,p); nextjet=gcd(jet,der,p)
                    # At a common zero, P(E)B=G_M, hence extra multiplicity
                    # iff G_M vanishes. All these nonzero roots are simple in G_M.
                    assert nextjet==gcd(jet,[1]*M,p)
                    assert gcd(nextjet,deriv(der,p),p)==[1]
                    groups+=1;positive+=len(block)>1;extra+=len(nextjet)>1
                    common=gcd(common,block,p)
                # The fiber-common divisor substituted at X^L divides H/X.
                # Conversely any full fiber has its y in every block gcd.
                sub=[0]*((len(common)-1)*L+1)
                for j,v in enumerate(common):sub[j*L]=v
                assert not rem(H[1:],sub,p)
                if L>1 and len(common)>1:full_positive.append((p,m,L,common))
                cases+=1
    # Strict prime-power example: old residue-degree bound allows it.
    q,a,p=31,4,6287;n=q**a
    assert prime(q) and prime(p) and pow(p,3,q)==1 and p%q!=1
    assert pow(p,3,q**3)==1 and pow(p,3,q**4)!=1
    assert p<=n<p*p
    m=n//p; L=q; b=3;h,t=divmod(m,L)
    assert (m,h,t)==(146,4,22) and b*L<=m-1 and b*t>h
    H=[pow(j,-1,p) for j in range(1,m+1)]
    g=root_order_gcd(H,n,p)
    g0=root_order_gcd(H,n//q,p)
    assert g==g0, (g,g0) # no primitive root, independent of Euler argument
    print('strict example:',q,a,p,n,m,L,b,'gcd degrees',len(g)-1,len(g0)-1)
    print('PASS:',cases,'fiber grids;',groups,'block transforms;',positive,'nonconstant block gcds;',extra,'extra multiplicities;',len(full_positive),'nonconstant full fiber gcds L>1')
    print('full-fiber positive controls (first five):',full_positive[:5])


if __name__=='__main__':main()
