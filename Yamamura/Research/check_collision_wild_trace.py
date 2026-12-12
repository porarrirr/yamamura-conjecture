#!/usr/bin/env python3
"""Reconstruct ramified trace Hasse signs from the leading uniformizer digits."""
from math import lcm
from time import monotonic

from flint import fmpz_poly
from sympy import Poly, cyclotomic_poly
from check_collision_residual_frobenius import X, char, exact_trace, tame_unit


def lift_factor(F,h,p,precision):
    hf = h
    j = F.set_modulus(p).exquo(h)
    ji = j.invert(h)
    H,J = h.set_domain("ZZ"),j.set_domain("ZZ")
    mod = p
    for _ in range(1,precision):
        E = Poly.from_list([int(z)//mod for z in (F-H*J).all_coeffs()],X,modulus=p)
        dH = (E*ji).rem(hf)
        dJ = (E-dH*j).exquo(hf)
        H += mod*dH.set_domain("ZZ")
        J += mod*dJ.set_domain("ZZ")
        mod *= p
    return fmpz_poly(list(map(int,reversed(H.all_coeffs()))))


def units_and_blocks(A,n,p,twisted,precision=8):
    level,m = 0,n
    while m%p == 0:
        level,m = level+1,m//p
    mod = p**precision
    A = [a%mod for a in A]
    F=Poly(X**m-1,X)
    out=[]
    for h,mul in F.set_modulus(p).factor_list()[1]:
        assert mul == 1
        f = h.degree()
        H = lift_factor(F,h,p,precision)
        eta = fmpz_poly([0,1]) % H
        hchar=lambda v: char(int(h.resultant(Poly.from_list(list(map(int,v.coeffs()))[::-1],
                                                          X,modulus=p))),p)
        minus_unit = char(-1,p)**f

        def mod_eta(t):
            return fmpz_poly([int(v)%mod for v in (t%H).coeffs()])

        def scalar_value(step):
            z = fmpz_poly([1])
            for _ in range(step):
                z=mod_eta(z*eta)
            v = fmpz_poly([])
            for c in reversed(A[::step]):
                v=mod_eta(z*v+c)
            return v

        def lead(t):
            return min((tame_unit(int(v),p)[0] for v in t.coeffs() if v),default=precision)

        for j in range(level+1):
            if j == 0:
                if h.eval(1) == 0:
                    continue
                b = fmpz_poly([])
                for c in reversed(A):
                    b=mod_eta(eta*b+c)
                if twisted:
                    b=mod_eta((1-eta)*b)
                k=lead(b)
                assert k<precision
                u=fmpz_poly([int(v)//p**k for v in b.coeffs()])
                out.append((k,f,(-1)**(f-1)*hchar(u)))
                continue
            g=cyclotomic_poly(p**j,X,polys=True).compose(Poly(X+1,X))
            e=g.degree()
            g=list(map(int,reversed(g.all_coeffs())))

            def multiply_z(b):
                vals=[fmpz_poly([])]+b
                tail=vals.pop()
                return [mod_eta(eta*(left+right-g[i]*tail))
                        for i,(left,right) in enumerate(zip(b,vals))]
            b=[fmpz_poly([]) for _ in range(e)]
            if all(c == 0 for i,c in enumerate(A) if i%p**j):
                b[0] = scalar_value(p**j)
            else:
                for c in reversed(A):
                    b=multiply_z(b)
                    b[0]=mod_eta(b[0]+c)
            if twisted:
                b=[mod_eta(x-y) for x,y in zip(b,multiply_z(b))]
            depth,i=min((e*lead(v)+i,i) for i,v in enumerate(b))
            k=depth//e
            assert k<precision
            # pi^e/p has residue -1. The derivative g' has depth
            # d=j*e-p^(j-1) and leading residue (-1)^j.
            d=j*e-p**(j-1)
            q,r=divmod(depth+d,e)
            u=fmpz_poly([(-1)**(k+j+q)*(int(v)//p**k) for v in b[i].coeffs()])
            def block(size, second):
                s=(-1)**(size*(f-1))*minus_unit**(size*(size-1)//2)
                u_sign=hchar(u)* (minus_unit if second else 1)
                return (q+int(second),size*f,s*u_sign**size)
            if e-r:
                out.append(block(e-r,False))
            if r:
                out.append(block(r,True))
    return out


def check(n,p):
    L=lcm(*range(1,n+1))
    A=[L]+[L//k for k in range(1,n+1)]
    AP=Poly.from_list(A[::-1],X)
    out=[]
    for twist in (False,True):
        bounds=units_and_blocks(A,n,p,twist)
        assert sum(rank for _,rank,_ in bounds)==n-1
        v=sum(e*rank for e,rank,_ in bounds)
        r=sum(rank for e,rank,_ in bounds if e%2)
        detchar=even=odd=1
        for e,_,unit in bounds:
            detchar*=unit
            if e%2: odd*=unit
            else: even*=unit
        hasse=char(-1,p)**(r*(r-1)//2)*even**r*odd**max(0,r-1)
        eh,ed=exact_trace(n,AP,twist,p)
        ve,ue=tame_unit(ed,p)
        assert ((v-ve)%2,detchar,hasse)==(0,char(ue,p),eh)
        out.append((v,ve,detchar,hasse,r))
    print(f"n={n}, p={p}, (packet and power-basis valuations, unit sign, Hasse sign, packet odd rank) {out}")


if __name__=="__main__":
    start=monotonic()
    for n,p in ((9,3),(21,3),(21,7),(25,5),(45,3),(45,5),(57,19)):
        check(n,p)
    print(f"Replay {monotonic()-start:.2f}s")

    # Optional actual large ramified case. No degree-n trace matrix is formed.
    import sys
    if sys.argv[1:] == ["--large"]:
        n,p=117**2,3
        L=lcm(*range(1,n+1))
        A=[L]+[L//k for k in range(1,n+1)]
        P,m=81,169
        mod=3**5
        assert n==P*m and all(x%mod==0 for i,x in enumerate(A) if i%P)
        folded=[0]*m
        for i,x in enumerate(A):
            folded[i%m]=(folded[i%m]+x)%mod

        def summary(data):
            v=sum(e*rank for e,rank,_ in data)
            r=sum(rank for e,rank,_ in data if e%2)
            even=odd=1
            for e,_,unit in data:
                if e%2: odd*=unit
                else: even*=unit
            hasse=char(-1,p)**(r*(r-1)//2)*even**r*odd**max(0,r-1)
            return v,even*odd,hasse

        for twist in (False,True):
            data=units_and_blocks(A,n,p,twist,precision=5)
            assert sum(rank for _,rank,_ in data)==n-1
            v,d,h=summary(data)
            base=units_and_blocks(folded,m,p,twist,precision=5)
            assert sum(rank for _,rank,_ in base)==m-1
            vb,db,hb=summary(base)
            assert (v,d,h)==(41320 if twist else 41316,1,1)
            assert ((v-vb)%2,d,h)==(0,db,hb)
            print("actual 117^2 at 3, twist, packet valuation, unit sign, Hasse sign:",
                  twist,v,d,h,"tame part agrees",flush=True)
