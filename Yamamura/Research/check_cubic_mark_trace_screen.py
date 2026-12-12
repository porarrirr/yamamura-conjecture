#!/usr/bin/env python3
"""Exact fixed-field trace support gcds; no witness-prime search."""
from time import perf_counter

from flint import fmpz, fmpz_poly, nmod_poly
from sympy import isprime, primerange, primitive_root


def lcm_prefix(n):
    L=fmpz(1)
    for p0 in primerange(2,n+1):
        p=int(p0)
        pp=p
        while pp*p<=n:
            pp*=p
        L*=pp
    return L


def rows(n,q,L,constant):
    v=[fmpz(0) for _ in range(q)]
    v[0]=constant*L
    for j in range(1,n+1):
        v[j%q]+=L//j
    return v


def coset_orbits(q,h):
    g=int(primitive_root(q))
    m=(q-1)//h
    return [[pow(g,j+m*k,q) for k in range(h)] for j in range(m)]


def trace_norm(row,shift,orbits):
    """Trace z^shift A(z) to the fixed field, then its rational norm."""
    q=len(row)
    phi=fmpz_poly([1]*q)
    const=len(orbits[0])*row[-shift%q]
    a=[sum((row[(u-shift)%q] for u in c),fmpz(0)) for c in orbits]
    # The determinant is the product of just [fixed field : Q] conjugates.
    norm=fmpz_poly([1])
    for i in range(len(a)):
        coeff=[fmpz(0)]*q
        coeff[0]=const
        for j,c in enumerate(orbits):
            for u in c:
                coeff[u]=a[(j-i)%len(a)]
        norm=norm*(fmpz_poly(coeff)%phi)%phi
    assert norm.degree()<=0
    return norm[0]


def index_gcd(row,orbits,label):
    g=0
    t=perf_counter()
    values=[]
    for shift in range(4):
        N=trace_norm(row,shift,orbits)
        g=fmpz(g).gcd(N)
        values.append(g)
        print(label,shift,N.bit_length(),"gcd",g if g.bit_length()<500 else f"{g.bit_length()} bits",
              "time",round(perf_counter()-t,3),flush=True)
        if g in (1,8,16):
            break
    return values


def run(q,h):
    n=q*q
    orbits=coset_orbits(q,h)
    L=lcm_prefix(n)
    lower=rows(n,q,L,1)
    upper_full_row=rows(q,q,lcm_prefix(q),q)
    return (index_gcd(lower,orbits,(q,"lower")),
            index_gcd(upper_full_row,orbits,(q,"upper-row")))



def cubic_pencils(q):
    n=q*q
    t=perf_counter()
    h=(q-1)//3
    Phi=fmpz_poly([1]*q)
    base=pow(int(primitive_root(q)),3,q)
    C=coset_orbits(q,h)

    def twist(x,m):
        y=[fmpz(0)]*q
        for i,a in enumerate(x):
            y[i*m%q]=a
        return fmpz_poly(y)%Phi

    def mul(x,y):
        v=[fmpz(0)]*q
        for i,c in enumerate(x*y):
            v[i%q]+=c
        offset=v[-1]
        return fmpz_poly([a-offset for a in v[:-1]])

    def segment(x,k):
        if k==1:
            return x
        v=segment(x,k//2)
        w=mul(v,twist(v,pow(base,k//2,q)))
        if k%2:
            w=mul(w,twist(x,pow(base,k-1,q)))
        return w

    def vec(x):
        a0=x[0]
        aa=[x[c[0]] for c in C]
        assert all(x[u]==aa[j] for j,c in enumerate(C) for u in c)
        return (a0-aa[2],aa[0]-aa[2],aa[1]-aa[2])

    B=[fmpz_poly([1])]
    B += [fmpz_poly([int(i in c) for i in range(q)])%Phi for c in C[:2]]
    structure=[[vec(mul(x,y)) for y in B] for x in B]

    def rot(x):
        a,b,c=x
        return (a-c,-c,b-c)

    def times(x,y):
        M=[fmpz(0)]*3
        for i,a in enumerate(x):
            for j,b in enumerate(y):
                u=a*b
                for k,c in enumerate(structure[i][j]):
                    M[k]+=u*c
        return M

    def plus(x,y):
        return [a+b for a,b in zip(x,y)]

    def audit(row,label):
        P=segment(fmpz_poly(row)%Phi,h)
        v=vec(P)
        assert vec(twist(P,int(primitive_root(q))))==rot(v)
        w=rot(v)
        u=rot(w)
        ab=times(v,w)
        abc=times(ab,u)
        J=plus(ab,plus(times(v,u),times(w,u)))
        assert J[1:]==[0,0] and abc[1:]==[0,0]
        G=J[0].gcd(abc[0])
        print(q,label,"N bits",abc[0].bit_length(),"J bits",J[0].bit_length(),"gcd",
              G if G.bit_length()<200 else str(G.bit_length())+" bits",
              "elapsed",round(perf_counter()-t,2),flush=True)
        return (abc[0],J[0],G)

    upper=rows(q,q,lcm_prefix(q),q)
    M3,I3,G3=audit(upper,"full relative row")
    # A direct independent resultant is inexpensive at the short row's height.
    assert Phi.resultant(fmpz_poly(upper))==M3
    N,J,G=audit(rows(n,q,lcm_prefix(n),1),"lower")
    inter=N.gcd(M3)
    print(q,"cross gcd",inter if inter.bit_length()<200 else str(inter.bit_length())+" bits",
         "elapsed",round(perf_counter()-t,2),flush=True)
    return (G,G3,inter)


def quartic_controls():
    q=223
    n=q*q
    for p,order in ((497291,1),(1345441,37)):
        assert isprime(p) and p>n and pow(p,order,n)==1
        assert p%n==1 if order==1 else p%q!=1
        quartic=nmod_poly([44329,-64,422,0,1],p)
        assert sorted((f.degree(),e) for f,e in quartic.factor()[1])==[(2,1),(2,1)]
        X=nmod_poly([0,1],p)
        F=nmod_poly([1]+[pow(j,-1,p) for j in range(1,n+1)],p)
        assert (X**n-1).gcd(F)==nmod_poly([1],p)
        print("quartic compatibility (not a contact)",p,order,flush=True)


if __name__=="__main__":
    from argparse import ArgumentParser
    parser=ArgumentParser()
    parser.add_argument("--additional",action="store_true")
    args=parser.parse_args()
    lo,hi=run(223,37)
    assert (lo[-1],hi[-1])==(16,8)
    g=cubic_pencils(223)
    assert g==(1,1,1)
    print("pencil gcds",g,flush=True)
    quartic_controls()
    if args.additional:
        for q,h in ((157,13),(229,19)):
            L,U=run(q,h)
            assert max(L[-1],U[-1])<q*q
