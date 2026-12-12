"""Modular relative norms using sparse conductor-stride reductions."""
from math import prod
from pathlib import Path
from sys import argv
from time import monotonic
from flint import fmpz,fmpz_poly
from sympy import factorint, primitive_root
from check_mixed_inert_packet_overlap import N, folded, phi, saturate
from check_inert_overlap_exact import relative


class Ring:
    def __init__(self,d,Q):
        self.d=d
        self.fs=factorint(d)
        self.rad=prod(self.fs)
        self.s=d//self.rad
        self.C=fmpz_poly(phi(self.rad))
        self.degree=self.C.degree()*self.s
        self.Q=Q

    def rem(self,A):
        d,s,Q=self.d,self.s,self.Q
        v=A.coeffs()
        if len(v)>d:
            for j in range(d,len(v)):
                v[j%d]+=v[j]
            del v[d:]
        if len(v)>self.degree:
            R=[0]*self.degree
            for k in range(s):
                b=(fmpz_poly(v[k::s])%self.C).coeffs()
                for j,x in enumerate(b):
                    R[k+j*s]=x
            v=R
        # Symmetric lifts keep Kronecker packet widths smaller.
        h=Q//2
        return fmpz_poly([z if -h<=z<=h else ((z+h)%Q)-h for z in v])

    def mul(self,A,B):
        return self.rem(A*B)

    def auto(self,A,g):
        out=[0]*self.d
        for j,a in enumerate(A.coeffs()):
            out[j*g%self.d]=a
        return self.rem(fmpz_poly(out))

    def orbit(self,A,g,k):
        if k==1:
            return A
        j=k//2; Z=self.orbit(A,g,j)
        T=self.mul(Z,self.auto(Z,pow(g,j,self.d)))
        if k%2:
            T=self.mul(T,self.auto(A,pow(g,k-1,self.d)))
        return T


def cubic_norm(d,A,Q):
    S=Ring(d//3,Q)
    c=A.coeffs()
    a,b,e=(S.rem(fmpz_poly(c[i::3])) for i in range(3))
    def cube(u):
        return S.mul(S.mul(u,u),u)
    return S.rem(cube(a)+cube(b).left_shift(1)+cube(e).left_shift(2)
                 -3*S.mul(S.mul(a,b),e).left_shift(1))


def modular_norm(d,A,Q,t=None):
    R=Ring(d,Q)
    A=R.rem(A)
    for p,e in R.fs.items():
        if e>1:
            if p==3:
                Z=cubic_norm(d,A,Q)
                if t is not None:
                    print("cubic contraction",d,"seconds",round(monotonic()-t,2),flush=True)
                return modular_norm(d//3,Z,Q,t)
            Z=R.orbit(A,1+d//p,p)
            c=Z.coeffs()
            assert all(x%Q==0 for j,x in enumerate(c) if j%p)
            if t is not None:
                print("modnorm contraction",d,p,"seconds",round(monotonic()-t,2),flush=True)
            return modular_norm(d//p,fmpz_poly(c[::p]),Q,t)
    for p in R.fs:
        m=d//p
        g=1+m*((int(primitive_root(p))-1)*pow(m,-1,p)%p)
        A=R.orbit(A,g,p-1)
    assert A.degree()<=0
    return A[0]%Q


def controls():
    from random import Random
    rng=Random(53361);cnt=0
    for d in (9,21,33,49,99,121,147,231):
        for Q in (105,1001,65537*65539,3**31*131):
            for _ in range(3):
                A=fmpz_poly([rng.randrange(-1000,1001) for _ in range(d+10)])
                assert modular_norm(d,A,fmpz(Q))==relative(d,A)%Q
                cnt+=1
    print("modular stride norm controls",cnt,flush=True)


if __name__=="__main__":
    if "--controls" in argv:
        controls()
    ds=[int(k) for k in argv[1:] if k!="--controls"]
    if ds:
        _,Q,_=[fmpz(int(s,16)) for s in Path('/tmp/yam33-chart.hex').read_text().splitlines()]
        for d in ds:
            assert d not in (1,33) and N%d==0
            t=monotonic()
            B=modular_norm(d,fmpz_poly(folded(d)),Q,t)
            H=Q.gcd(B)
            print("cross modular norm",d,"gcd bits",H.bit_length(),"seconds",round(monotonic()-t,2),flush=True)
            Q=saturate(Q,H)
        print("modular-norm safe bits",Q.bit_length(),"nonsquare",not Q.is_square(),flush=True)
