#!/usr/bin/env python3
"""Replay dyadic one-packet switching and one mixed-radical support cut."""
from math import gcd
from itertools import product

from flint import fmpz, fmpz_poly, nmod_poly
from sympy import Symbol, cyclotomic_poly, isprime, primerange, primitive_root
from time import perf_counter


def table(d):
    if d==91:
        g7={pow(3,j,7):j%3 for j in range(6)}
        g13={pow(2,j,13):j%3 for j in range(12)}
        return {a:2*(g7[a%7]+g13[a%13])%3 for a in range(1,91) if gcd(a,91)==1}
    return {pow(3,j,d):j%3 for j in range(d-1)}


def cyclo(j):
    p=cyclotomic_poly(j,Symbol('X'),polys=True)
    return list(map(int,reversed(p.all_coeffs())))


def ring(j):
    f=nmod_poly(cyclo(j),2).factor()[1][0][0]
    ff=nmod_poly(list(map(int,f)),8)
    X=nmod_poly([0,1],8)
    z=X.pow_mod(2**f.degree(),ff)
    assert z.pow_mod(j,ff)==1
    assert all(z.pow_mod(j//q,ff)!=1 for q in map(int,primerange(2,j+1)) if j%q==0)
    powers=[X**0]
    for _ in range(1,j):
        powers.append((powers[-1]*z)%ff)
    return ff,powers


def direct_profile(d,j,l=3):
    label=table(d) if l==3 else {pow(3,j,d):j%l for j in range(d-1)}
    assert label[2]==0 and label[3]==1 and label[d-1]==0
    ff,z=ring(j)
    one=z[0]
    dig=[]
    for i in range(l):
        N=one
        for a in range(1,j):
            if gcd(a,j)==1 and label[a%d]==i:
                P=one+2*(z[-2*a%j]-z[2*a%j])+4*(z[-3*a%j]+z[-a%j]+z[a])
                N=(N*P)%ff
        assert N in (one,5*one)
        dig.append(int(N==5*one))
    return tuple(dig)


def verify_probe(d):
    label=table(d)
    assert len(label)==sum(gcd(a,d)==1 for a in range(d))
    phi=fmpz_poly(cyclo(d))
    eta=[fmpz_poly([int(label.get(a)==i) for a in range(d)])%phi for i in range(3)]
    if d==31:
        ds=[1+e for e in eta]; expected=-2
    elif d==91:
        ds=[1+2*eta[i]+eta[(i+2)%3] for i in range(3)]; expected=8
    else:
        ds=[1-eta[i]-2*eta[(i+1)%3] for i in range(3)]; expected=8
    assert (ds[0]*ds[1]*ds[2])%phi==expected
    d2=nmod_poly(cyclo(d),2)
    assert sum(g.degree() for g,e in nmod_poly(list(ds[0]),2).gcd(d2).factor()[1])*3==d2.degree()
    a=direct_profile(d,d)
    assert sum(a)==2
    b=a[1:]+a[:1]
    diff=tuple(u^v for u,v in zip(a,b))
    assert sum(diff)==2
    for rest in product((0,1),repeat=3):
        first=tuple(u^v for u,v in zip(rest,a))
        second=tuple(u^v for u,v in zip(rest,b))
        assert first!=(0,0,0) or second!=(0,0,0)
        for mark in range(3):
            ea=tuple(int(k!=mark) for k in range(3))
            v0=sum(u*v for u,v in zip(ea,first))%2
            v1=sum(u*v for u,v in zip(ea,second))%2
            assert v0^v1==sum(u*v for u,v in zip(ea,diff))%2
    print("conductor",d,"signed probe norm",expected,"switch profile",a,"->",b,flush=True)


def mixed_controls():
    # 3, 9, and 7 do alter background profiles; a repeated base
    # factor (31²) makes this particular packet dyadically trivial.
    for j in (31,93,155,217,279,961):
        v=direct_profile(31,j)
        print("base 31, conductor",j,"dyadic profile",v,flush=True)
        if j==961:
            assert v==(0,0,0)
    for d,t in ((31,15),(223,3),(91,5)):
        n=(d*t)**2
        M=1<<(n.bit_length()-1)
        assert 6*M<4*n<7*M and n%(d*d)==0 and (t%d)!=0


def small_support(d,n,r):
    counts={1:0,r:0}
    hits=[]
    for p in map(int,primerange(3,n+1)):
        if p==d or pow(p,r,d)!=1:
            continue
        f=1 if p%d==1 else r
        Q=p
        while Q*p<=n:
            Q*=p
        b=n//Q
        if b-1<f: # remove the initial monomial X
            continue
        counts[f]+=1
        H=nmod_poly([pow(i,-1,p) for i in range(1,b+1)],p)
        G=H.gcd(nmod_poly([1]*d,p))
        if G.degree()>0:
            hits.append((p,G.degree(),f))
    print("anchor",n,"below-degree eligible primes",counts,"contacts",hits,flush=True)
    return counts,hits


def mixed_sextic_trace():
    t=perf_counter()
    q=223
    n=(3*q)**2
    m,h=6,37
    g=3
    assert len({pow(g,j,q) for j in range(q-1)})==q-1
    cosets=[[pow(g,j+m*k,q) for k in range(h)] for j in range(m)]
    phi=fmpz_poly([1]*q)
    basis=[fmpz_poly([1])]+[fmpz_poly([int(i in c) for i in range(q)])%phi for c in cosets[:-1]]
    def coordinates(y):
        a=[y[c[0]] for c in cosets]
        assert all(y[u]==a[i] for i,c in enumerate(cosets) for u in c)
        return [y[0]-a[-1],*[v-a[-1] for v in a[:-1]]]
    M=[[coordinates((x*y)%phi) for y in basis] for x in basis]
    nz=[[(i,j,b) for i in range(m) for j in range(m) if (b:=int(M[i][j][k]))] for k in range(m)]
    def mul(x,y):
        P=[[u*v for v in y] for u in x]
        return [sum((P[i][j]*b for i,j,b in seq),fmpz(0)) for seq in nz]
    def rot(x):
        z=x[-1]
        return [x[0]-z,-z,*[a-z for a in x[1:-1]]]
    def trace_norm(row,s):
        a=[sum((row[(u-s)%q] for u in c),fmpz(0)) for c in cosets]
        x=[h*row[-s%q]-a[-1],*[v-a[-1] for v in a[:-1]]]
        prod=x
        for _ in range(1,m):
            x=rot(x)
            prod=mul(prod,x)
        assert all(v==0 for v in prod[1:])
        return prod[0]
    L=fmpz(1)
    for p0 in primerange(2,n+1):
        p=int(p0); e=p
        while e*p<=n:e*=p
        L*=e
    row=[fmpz(0)]*q
    row[0]=L
    for i in range(1,n+1):
        row[i%q]+=L//i
    print("mixed lcm bits",L.bit_length(),"seconds",round(perf_counter()-t,2),flush=True)
    g0=fmpz(0)
    for s in range(3):
        N=trace_norm(row,s)
        g0=g0.gcd(N)
        print(s,N.bit_length(),"gcd",int(g0) if g0.bit_length()<200 else f"{g0.bit_length()} bits",
              "elapsed",round(perf_counter()-t,2),flush=True)
    assert g0==8


def septic_probe_and_collision():
    q,n,p0=953,953**2,555941
    l=7
    label={pow(3,j,q):j%l for j in range(q-1)}
    assert isprime(q) and len(label)==q-1 and label[2]==0 and label[3]==1
    assert isprime(p0) and n//2 < p0 <= n and pow(p0,(q-1)//l,q)==1
    M=1<<(n.bit_length()-1)
    assert 6*M<4*n<7*M
    phi=fmpz_poly([1]*q)
    eta=[fmpz_poly([int(label.get(j)==i) for j in range(q)])%phi for i in range(l)]
    N=fmpz_poly([1])
    for i in range(l):
        B=-3+2*eta[(i+3)%l]-2*eta[(i+4)%l]+eta[(i+5)%l]
        N=(N*B)%phi
        if i==0:
            assert nmod_poly([1]*q,2).gcd(nmod_poly(list(B),2)).degree()==136
    assert int(N[0])==8*p0 and N.degree()==0
    v=direct_profile(q,q,l)
    assert sum(v)==2 and sum(a^b for a,b in zip(v,v[1:]+v[:1]))==2
    print("noncubic probe: norm",N[0],"auxiliary",p0,"dyadic profile",v,flush=True)

    counts,hits=small_support(q,n,17)
    assert counts=={1:39,17:84} and hits==[(1907,2,1)]
    p=1907
    assert p*p>n and p%q==1 and p%(q*q)!=1 and n//p<q
    X=nmod_poly([0,1],p)
    inv=[0]+[pow(j,-1,p) for j in range(1,p)]
    H=nmod_poly(inv[:n//p+1],p)
    D=(X-1461)*(X-1094)
    assert H.gcd(nmod_poly([1]*q,p))==D
    ref=pow(int(primitive_root(p)),2,p)
    exponents={pow(ref,j,p):j for j in range(q)}
    assert [label[exponents[x]] for x in (1461,1094)]==[1,1]
    C=[0]*q
    C[0]=p
    mod=p*p
    for j in range(1,n+1):
        c=pow(j//p,-1,mod) if j%p==0 else p*inv[j%p]
        C[j%q]=(C[j%q]+c)%mod
    out=[]
    for x in (1461,1094):
        z=pow(x,p,mod)
        assert pow(z,q,mod)==1
        y=0
        for c in reversed(C):
            y=(y*z+c)%mod
        assert y%p==0
        out.append(y//p)
    assert out==[551,404]
    full=nmod_poly([1]*n,p)
    regular,rem=divmod(full,D)
    assert not rem
    unit=int(regular.resultant(H))*out[0]*out[1]%p
    assert unit==313 and pow(unit,(p-1)//2,p)==1
    assert pow(-out[0]*out[1]%p,(p-1)//2,p)==p-1
    assert pow((-out[0]*out[1]*(1-1461)*(1-1094))%p,(p-1)//2,p)==1
    print("sole small septic collision: both depth-one contacts in same branch;",
          "square unit",unit,"local signs (-,+); no mark",flush=True)


if __name__=="__main__":
    for d in (31,91,223):
        verify_probe(d)
    mixed_controls()
    assert small_support(223,(3*223)**2,37)==({1:82,37:194},[])
    mixed_sextic_trace()
    septic_probe_and_collision()
