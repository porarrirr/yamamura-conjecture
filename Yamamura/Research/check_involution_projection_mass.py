#!/usr/bin/env python3
"""Exact norms and local controls for balanced involution norm ratios."""
from itertools import combinations, product
from math import gcd, lcm, prod, isqrt

from sympy import Matrix, Poly, QQ, Symbol, cyclotomic_poly, divisors, factorint
from sympy import n_order, primerange, totient
from sympy.matrices.normalforms import hermite_normal_form
from sympy.ntheory.modular import crt

X = Symbol("x")


def vp(a,p):
    assert a
    e=0
    while a%p==0:
        e+=1
        a//=p
    return e


def block_exponents(d, blocks):
    factors=factorint(d)
    assert set().union(*map(set,blocks))==set(factors)
    assert sum(map(len,blocks))==len(factors)
    moduli=[q**a for q,a in factors.items()]
    groups=[]
    for signs in product((1,-1),repeat=len(blocks)):
        rs=[signs[next(i for i,b in enumerate(blocks) if q in b)] for q in factors]
        r=int(crt(moduli,rs)[0])
        groups.append((prod(signs),r))
    pos=tuple(r for a,r in groups if a==1)
    neg=tuple(r for a,r in groups if a==-1)
    assert len(pos)==len(neg)==2**(len(blocks)-1)
    assert sum(pos)%d==sum(neg)%d==0
    assert len(set(pos+neg))==2**len(blocks) and all(gcd(r,d)==1 for r in pos+neg)
    return pos,neg


class Ring:
    def __init__(self,d):
        self.d=d
        self.phi=Poly(cyclotomic_poly(d,X),X)
        self.m=self.phi.degree()
        self.pol=[int(t) for t in self.phi.all_coeffs()[::-1]]
        self.pow=[[1]+[0]*(self.m-1)]
        for j in range(1,d):
            self.pow.append(self.by_x(self.pow[-1]))
        assert self.by_x(self.pow[-1])==self.pow[0]

    def by_x(self,a):
        z=a[-1]
        return [a[i-1]*(i>0)-z*self.pol[i] for i in range(self.m)]

    def mul(self,a,b,mod=None):
        out=[0]*(2*self.m-1)
        for i,v in enumerate(a):
            for j,w in enumerate(b):
                out[i+j]+=v*w
        for i in range(len(out)-1,self.m-1,-1):
            k=out[i]
            for j,w in enumerate(self.pol[:-1]):
                out[i-self.m+j]-=k*w
        return [t if mod is None else t%mod for t in out[:self.m]]

    def row(self,c,p=1):
        ans=[0]*self.m
        for i,r in enumerate(c):
            if r:
                for j,w in enumerate(self.pow[i*p%self.d]):
                    ans[j]+=r*w
        return ans

    def multiply_matrix(self,a):
        cols=[a]
        for _ in range(1,self.m):
            cols.append(self.by_x(cols[-1]))
        return Matrix(cols).T

    def norm(self,a):
        return abs(int(self.phi.resultant(Poly.from_list(a[::-1],X))))

    def conj_products(self,A,S,mod=None):
        a=self.pow[0]
        for r in S:
            if mod:
                a=self.mul(a,self.row(A,r),mod)
            else:
                a=self.mul(a,self.row(A,r))
        return a


def compressed(n,d,L=None):
    if L is None:
        L=lcm(*range(1,n+1))
    a=[0]*d
    a[0]=L
    for j in range(1,n+1):
        a[j%d]+=L//j
    return a


def strip(y,n):
    for p in factorint(n):
        y//=p**vp(y,p)
    return y


def is_square(x):
    return isqrt(x)**2==x


def norm_profile(n,d,blocks,override=None):
    A=compressed(n,d) if override is None else override
    ring=Ring(d)
    hs,ts=block_exponents(d,blocks)
    h=len(hs)
    B,C=[ring.conj_products(A,S) for S in (hs,ts)]
    r=ring.norm(ring.row(A))
    assert r and B!=C
    # Traces of an integral power basis span M over Q. Work on a
    # small rational basis of M, not on an oversized ideal matrix in K.
    V=Matrix([[sum(ring.pow[j*s%d][i] for s in hs)
               for j in range(ring.m)] for i in range(ring.m)])
    _,piv=V.rref()
    V=V[:,list(piv)]
    _,rows=V.T.rref()
    rows=list(rows)
    Vinv=V[rows,:].inv()
    BB,CC=[Vinv*(ring.multiply_matrix(a)*V)[rows,:] for a in (B,C)]
    assert V*BB==ring.multiply_matrix(B)*V and V*CC==ring.multiply_matrix(C)*V
    assert abs(QQ.to_sympy(BB.to_DM(domain=QQ).det()))==r and len(rows)==ring.m//h
    U=BB*CC.inv()
    pol=U.to_DM(domain=QQ).charpoly()
    E=lcm(*(int(v.denominator) for v in pol))
    assert r%E==0 and is_square(strip(r//E,n))
    J=abs(QQ.to_sympy((U-Matrix.eye(len(rows))).to_DM(domain=QQ).det()))*E
    assert J.is_Integer and J>0
    # Independent small exact ideal HNF in the entire ring K.
    if ring.m<=12:
        N=r**h
        D=hermite_normal_form(ring.multiply_matrix(B).row_join(ring.multiply_matrix(C)),D=N)
        g=prod(abs(int(D[i,i])) for i in range(ring.m))
        assert N//g==E**h and N%g==0
    if override is None:
        M=prod(primerange(n//2+1,n+1))
        assert int(J) % M**(ring.m//h)==0
        # The monic residue calculation is checked separately.
        for p in primerange(n//2+1,n+1):
            assert n%p and r%p and E%p
    return r,E,ring.m//h


def primitive_minus_two(d):
    # Full factorization only for the small finite control d, not for the norms.
    c=abs(int(Poly(cyclotomic_poly(d,X),X).eval(-2)))
    candidates=factorint(c)
    p=next(p for p in candidates if p%d==1 and n_order(-2,p)==d)
    assert pow(-2,d,p)==1 and (-2)%p not in (0,1)
    return p


def nonidentity_certificate(n,d,blocks):
    r=Ring(d)
    hs,ts=block_exponents(d,blocks)
    base=[2,1]+[0]*(d-2)
    B,C=[r.conj_products(base,S) for S in (hs,ts)]
    p0=primitive_minus_two(d)
    assert poly_eval(B,-2,p0)==0 and poly_eval(C,-2,p0)!=0
    M=prod(primerange(n//3+1,n//2+1))
    assert M>2*3**len(hs)
    return p0


def poly_eval(c,x,p):
    y=0
    for z in c[::-1]:
        y=(x*y+z)%p
    return y


def order_character(d,p,blocks):
    f=int(n_order(p,d))
    if f%2:
        return 0
    invol=pow(p,f//2,d)
    hs,ts=block_exponents(d,blocks)
    if invol in ts:
        return -1
    if invol in hs:
        return 1
    return 0


def band_control(n,d,blocks):
    # Only the leading normalized polynomial, computed independently as F_n*p mod p.
    r=Ring(d)
    hs,ts=block_exponents(d,blocks)
    a=0
    for p in primerange(n//3+1,n+1):
        if n%p==0 or p*p<=n:
            continue
        c=[0]*d
        for k in range(p,n+1,p):
            c[k%d]=pow(k//p,-1,p)
        B,C=[r.conj_products(c,S,p) for S in (hs,ts)]
        if 2*p>n:
            assert B==C==[1]+[0]*(r.m-1)
        else:
            b=[2,1]+[0]*(d-2)
            D,E=[r.conj_products(b,S,p) for S in (hs,ts)]
            for u,v in [(B,D),(C,E)]:
                vv=r.row(v,p)
                assert u==[y*pow(2,-len(hs),p)%p for y in vv]
        a+=1
    return a


def support_algebra_controls():
    count=0
    for n,blocks in ((441,((3,),(7,))),(5625,((3,),(5,))),
                     (27225,((3,),(5,),(11,)))):
        for p in primerange(2,120):
            if n%p==0:
                continue
            fmax=max(vp(int(n_order(p,q)),2) for q in factorint(n))
            main=order_character(n,p,blocks)
            for d in divisors(n):
                if set(factorint(d))==set(factorint(n)):
                    assert order_character(d,p,blocks)==main
                    f=int(n_order(p,d))
                    assert vp(f,2)==fmax
                    count+=1
    return count


def strict_synthetic_elimination():
    # An actual cyclotomic algebra, but a synthetic input A (not F_n).
    n,d,p=45,15,11
    bs=((3,),(5,))
    K=Ring(d)
    g=Poly(K.phi,X,modulus=p).factor_list()[1][0][0]
    A=[int(v) for v in g.all_coeffs()[::-1]]
    assert g.degree()==2 and order_character(d,p,bs)==-1
    r,E,_=norm_profile(n,d,bs,override=A)
    assert vp(r,p)==2 and vp(E,p)==0
    return n,d,p,r,E


def actual_hard_elimination():
    # A strict actual Q3 example, at a huge n but only one exact tame row.
    n,s,d,p,e,cap=6526539369,80787,21,13,8,4
    assert n==s*s and n%d==0 and n%p
    t=1<<(n.bit_length()-1)
    assert 6*t<=4*n<7*t and 8*p**e<=n<9*p**e
    assert order_character(n,p,((7,),(3,3847)))==-1
    assert order_character(d,p,((7,),(3,)))==-1
    mod=p**cap
    stride=p**(e-cap+1)
    A=[0]*d
    A[0]=p**e % mod
    for k in range(stride,n+1,stride):
        a=vp(k,p)
        A[k%d]=(A[k%d]+p**(e-a)*pow(k//p**a,-1,mod))%mod
    K=Ring(d)
    r=K.norm(K.row(A))
    assert vp(r,p)==2
    g=Poly(K.phi,X,modulus=p).gcd(Poly.from_list(K.row(A)[::-1],X,modulus=p))
    assert g.degree()==2 and g.is_irreducible
    hs,ts=block_exponents(d,((7,),(3,)))
    B,C=[K.conj_products(A,S,mod) for S in (hs,ts)]
    BV,CV=[K.multiply_matrix(z) for z in (B,C)]
    # Truncating each local depth at cap is harmless here: B has at
    # most depth 2 in each active prime, with all others units.
    assert vp(K.norm(B),p)==4
    J=hermite_normal_form(BV.row_join(CV).row_join(mod*Matrix.eye(K.m)))
    gnorm=prod(abs(int(J[i,i])) for i in range(K.m))
    assert vp(gnorm,p)==4
    return n,d,p,e,g.as_expr(),2,0


def enlarged_cut_controls():
    rows=0
    for n,bs in ((441,((3,),(7,))),(5625,((3,),(5,))),
                 (27225,((3,),(5,),(11,))),(1334025,((3,5),(7,),(11,)))):
        ns=[prod(q**factorint(n)[q] for q in b) for b in bs]
        assert prod(ns)==n
        ds=[int(d) for d in divisors(n) if all(any(d%q==0 for q in b) for b in bs)]
        assert sum(int(totient(d)) for d in ds)==prod(m-1 for m in ns)
        for p in primerange(2,180):
            if n%p==0 or order_character(n,p,bs)!=-1:
                continue
            for d in ds:
                db=tuple(tuple(q for q in b if d%q==0) for b in bs)
                assert order_character(d,p,db)==-1
                rows+=1
    return rows


if __name__=="__main__":
    print("unchanged full-support involutions:",support_algebra_controls())
    total=0
    for n,d,bs in ((45,15,((3,),(5,))),(441,21,((3,),(7,))),
                   (105,105,((3,),(5,),(7,))),(315,105,((3,),(5,),(7,))),
                   (165,33,((3,),(11,)))):
        R,E,degree=norm_profile(n,d,bs)
        for p in primerange(2,240):
            if n%p==0:
                continue
            sign=order_character(d,p,bs)
            if sign==-1:
                assert E%p
            elif sign==1:
                assert vp(E,p)%2==0
        total+=band_control(n,d,bs)
        p0=nonidentity_certificate(n,d,bs)
        print("n,d,M-degree,Rbits,Ebits,primitive prime:",n,d,degree,
              R.bit_length(),E.bit_length(),p0,flush=True)
    print("exact modular band cells:",total)
    print("strict synthetic inert projection:",strict_synthetic_elimination())
    print("strict actual Q3 elimination:",actual_hard_elimination())
    print("enlarged cut pattern rows:",enlarged_cut_controls())
