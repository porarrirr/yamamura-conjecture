"""Modular relative norms using sparse conductor-stride reductions."""
from math import prod
from pathlib import Path
from sys import argv
from time import monotonic
from flint import fmpz,fmpz_poly
from sympy import factorint, primitive_root
from check_mixed_inert_packet_overlap import N, folded, phi, saturate, lcm_denominators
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
        if "--lowmem" in argv and max(A.degree(),B.degree())>420:
            return self.blocked_mul(A,B,400)
        if "--block" in argv and max(A.degree(),B.degree())>3000:
            return self.blocked_mul(A,B)
        return self.rem(A*B)

    def blocked_mul(self,A,B,w=1200):
        a=A.coeffs(); b=B.coeffs()
        a=[fmpz_poly(a[j:j+w]) for j in range(0,len(a),w)]
        b=[fmpz_poly(b[j:j+w]) for j in range(0,len(b),w)]
        v=[0]*self.d
        for i,u in enumerate(a):
            for j,t in enumerate(b):
                k0=(i+j)*w
                for k,x in enumerate((u*t).coeffs()):
                    v[(k0+k)%self.d]+=x
        return self.rem(fmpz_poly(v))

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
    out=cube(a)
    out=S.rem(out+cube(b).left_shift(1))
    out=S.rem(out+cube(e).left_shift(2))
    return S.rem(out-3*S.mul(S.mul(a,b),e).left_shift(1))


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


def stream_cubic(n,Q,t=None):
    assert n%9==0
    R=Ring(n//3,Q)
    if n==N:
        L=lcm_denominators()
    else:
        from math import lcm
        L=fmpz(lcm(*range(1,n+1)))
    def slice(j):
        c=[fmpz(0)]*(n//3)
        if j==0:c[0]=L+L//n
        for k in range(j if j else 3,n,3):
            c[k//3]+=L//k
        return R.rem(fmpz_poly(c))
    a,b,c=(slice(j) for j in range(3))
    if t is not None: print("streamed cubic slices",round(monotonic()-t,2),flush=True)
    def cube(u):
        return R.mul(R.mul(u,u),u)
    x=cube(a)
    if t is not None: print("first cube",round(monotonic()-t,2),flush=True)
    x=R.rem(x+cube(b).left_shift(1))
    x=R.rem(x+cube(c).left_shift(2))
    x=R.rem(x-3*R.mul(R.mul(a,b),c).left_shift(1))
    if t is not None: print("streamed cubic contraction",round(monotonic()-t,2),flush=True)
    return modular_norm(n//3,x,Q,t)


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
    for d in [33,77,121,147,231,847]:
        R=Ring(d,fmpz(1001))
        for w in [3,7,32]:
            a=R.rem(fmpz_poly([rng.randrange(-100,101) for _ in range(d)]))
            b=R.rem(fmpz_poly([rng.randrange(-100,101) for _ in range(d)]))
            assert R.blocked_mul(a,b,w)==R.rem(a*b)
    for n in [9,45,63,99,189,225]:
        from math import lcm
        L=lcm(*range(1,n+1))
        A=fmpz_poly([L]+[L//j for j in range(1,n+1)])
        assert stream_cubic(n,fmpz(65537))==relative(n,A)%65537
    print("blocked convolution / streamed cubic controls 18 / 6",flush=True)


if __name__=="__main__":
    if "--controls" in argv:
        controls()
    ds=[int(k) for k in argv[1:] if k not in ("--controls","--block","--lowmem")]
    if ds:
        _,Q,_=[fmpz(int(s,16)) for s in Path('/tmp/yam33-chart.hex').read_text().splitlines()]
        for d in ds:
            assert d not in (1,33) and N%d==0
            t=monotonic()
            B=stream_cubic(N,Q,t) if d==N and "--block" in argv else modular_norm(d,fmpz_poly(folded(d)),Q,t)
            H=Q.gcd(B)
            print("cross modular norm",d,"gcd bits",H.bit_length(),"seconds",round(monotonic()-t,2),flush=True)
            Q=saturate(Q,H)
        print("modular-norm safe bits",Q.bit_length(),"nonsquare",not Q.is_square(),flush=True)
