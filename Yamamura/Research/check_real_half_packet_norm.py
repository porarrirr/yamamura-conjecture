"""Exact modular cyclotomic norms via conjugation-first symmetric coefficients."""
from math import gcd,prod
from sys import argv
from time import monotonic
from flint import fmpz,fmpz_poly
from sympy import factorint
from check_frobenius_row_cross_cut import N,Packet,original,phi,rel_norm,chart_modulus


class RealRing:
    """Store c0 + sum ck*(X^k+X^-k), k at most (d-1)/2.

    The second member of an element is a tagged exponent of 2. The
    represented value is the intended field value times this power of 2.
    """
    def __init__(self,d,Q,w):
        assert d%2 and Q%2
        self.d=d
        self.m=(d-1)//2
        self.Q=Q
        self.h=Q//2
        self.w=w
        self.factors=factorint(d)
        self.rad=prod(self.factors)
        self.s=d//self.rad
        self.C=fmpz_poly(phi(self.rad))
        self.degree=self.C.degree()*self.s

    def residue(self,a):
        return a if -self.h<=a<=self.h else (a+self.h)%self.Q-self.h

    def index(self,i):
        j=i%self.d
        return min(j,self.d-j)

    def reduce_rows(self,v):
        """Normal-basis reduction of a symmetric periodic polynomial, by stride."""
        for r in range(self.s):
            c=fmpz_poly([v[self.index(r+j*self.s)] for j in range(self.rad)])%self.C
            yield r,c.coeffs()

    def normal(self,v):
        v,e=v
        out=[0]*self.degree
        for r,c in self.reduce_rows(v):
            for j,u in enumerate(c):out[r+j*self.s]=self.residue(u)
        return fmpz_poly(out)

    def normalize(self,v,e):
        """Project the normal-basis representative back to the symmetric half."""
        out=[0]*(self.m+1)
        for r,c in self.reduce_rows(v):
            for j,u in enumerate(c):
                k=r+j*self.s
                out[self.index(k)]+=(2*u if k==0 else u)
        return [self.residue(x) for x in out],e+1

    def from_normal(self,A,e):
        """An already invariant normal-basis element."""
        out=[0]*(self.m+1)
        for j,c in enumerate(A.coeffs()):
            out[self.index(j)]+=(2*c if j==0 else c)
        return [self.residue(x) for x in out],e+1

    def blocks(self,c):
        return [fmpz_poly(c[j:j+self.w])
                for j in range(0,len(c),self.w)]

    def diagonal_conv(self,a,b):
        """Accumulate one block diagonal in FLINT before unpacking it."""
        w=self.w
        na=(len(a)+w-1)//w
        nb=(len(b)+w-1)//w
        for h in range(na+nb-1):
            S=fmpz_poly([0])
            for i in range(max(0,h-nb+1),min(na,h+1)):
                j=h-i
                U=fmpz_poly(a[i*w:(i+1)*w])
                V=fmpz_poly(b[j*w:(j+1)*w])
                S+=U*V
            yield h*w,S

    def grouped_mul(self,A,B):
        a,e=A;b,f=B
        out=[a[0]*b[0]]+[a[0]*b[i]+b[0]*a[i] for i in range(1,self.m+1)]
        for h,P in self.diagonal_conv(a[1:],b[1:]):
            for k,x in enumerate(P.coeffs()):out[self.index(h+k+2)]+=x
        for h,P in self.diagonal_conv(a[1:],b[:0:-1]):
            for k,x in enumerate(P.coeffs()):
                j=h+k-(self.m-1)
                out[abs(j)]+=(2*x if j==0 else x)
        return self.normalize([self.residue(x) for x in out],e+f)

    def realify(self,A):
        old=self.w
        if "--adaptive" in argv:
            bits=max(1,A.height_bits())
            self.w=min(max(1,A.degree()+1),max(old,650_000_000//bits))
        try:
            return self.realify_fixed(A)
        finally:
            self.w=old

    def realify_fixed(self,A):
        """Circular autocorrelation, keeping only nonnegative differences."""
        a=A.coeffs()
        P=self.blocks(a)
        out=[0]*(self.m+1)
        for i,u in enumerate(P):
            for j in range(i+1):
                length=min(self.w,len(a)-j*self.w)
                k0=(i-j)*self.w-(length-1)
                for k,x in enumerate((u*fmpz_poly(a[j*self.w:j*self.w+length][::-1])).coeffs()):
                    if k0+k>=0:
                        out[self.index(k0+k)]+=x
        return self.normalize([self.residue(x) for x in out],0)

    def mul(self,A,B):
        old=self.w
        if "--adaptive" in argv:
            bits=max(1,max((abs(x).bit_length() for x in A[0]),default=1),
                       max((abs(x).bit_length() for x in B[0]),default=1))
            self.w=min(max(1,self.m),max(old,650_000_000//bits))
        try:
            return self.mul_fixed(A,B)
        finally:
            self.w=old

    def mul_fixed(self,A,B):
        if "--diag" in argv:
            return self.grouped_mul(A,B)
        a,e=A;b,f=B
        if "--conserve" in argv:
            return self.lazy_mul(A,B)

        out=[a[0]*b[0]]+[a[0]*b[i]+b[0]*a[i] for i in range(1,self.m+1)]
        P,K=self.blocks(a[1:]),self.blocks(b[1:])
        for i,u in enumerate(P):
            for j,t in enumerate(K):
                k0=(i+j)*self.w+2
                for k,x in enumerate((u*t).coeffs()):
                    out[self.index(k0+k)]+=x
        del K
        K=self.blocks(b[:0:-1])
        for i,u in enumerate(P):
            for j,t in enumerate(K):
                k0=(i+j)*self.w-(self.m-1)
                for k,x in enumerate((u*t).coeffs()):
                    w=k0+k
                    out[abs(w)]+=(2*x if w==0 else x)
        return self.normalize([self.residue(x) for x in out],e+f)

    def lazy_mul(self,A,B):
        """Use only temporary convolution blocks, not persistent block copies."""
        a,e=A; b,f=B
        out=[a[0]*b[0]]+[a[0]*b[i]+b[0]*a[i] for i in range(1,self.m+1)]
        bz=b[:0:-1]
        for i in range(0,self.m,self.w):
            u=fmpz_poly(a[1+i:1+i+self.w])
            for j in range(0,self.m,self.w):
                v=fmpz_poly(b[1+j:1+j+self.w])
                for k,x in enumerate((u*v).coeffs()):
                    out[self.index(i+j+k+2)]+=x
            for j in range(0,self.m,self.w):
                v=fmpz_poly(bz[j:j+self.w])
                for k,x in enumerate((u*v).coeffs()):
                    h=i+j+k-(self.m-1)
                    out[abs(h)]+=(2*x if h==0 else x)
        return self.normalize([self.residue(x) for x in out],e+f)

    def auto(self,A,g):
        a,e=A
        out=[a[0]]+[0]*self.m
        for j in range(1,self.m+1):out[self.index(j*g)]=a[j]
        return out,e

    def orbit(self,A,g,k):
        if k==1:return A
        i=k//2; H=self.orbit(A,g,i)
        T=self.mul(H,self.auto(H,pow(g,i,self.d)))
        return self.mul(T,self.auto(A,pow(g,k-1,self.d))) if k%2 else T


def descend(R,A,t=None,tail=0):
    d=R.d
    if tail and d<=tail:
        if t is not None:
            print("squared support tail",d,"seconds",round(monotonic()-t,2),flush=True)
        # Full-field norm of a real element is the square of its real norm.
        # The tag of 2 is a unit, so this preserves precisely the support.
        return rel_norm(d,R.normal(A),R.Q)
    for p,v in R.factors.items():
        if v>1:
            B=R.orbit(A,1+d//p,p)
            P=R.normal(B); c=P.coeffs()
            assert all(x%R.Q==0 for j,x in enumerate(c) if j%p)
            S=RealRing(d//p,R.Q,R.w)
            if t is not None:
                print("real contraction",d,p,"seconds",round(monotonic()-t,2),flush=True)
            return descend(S,S.from_normal(fmpz_poly(c[::p]),B[1]),t,tail)
    if d>1:
        G=[j for j in range(1,R.m+1) if gcd(j,d)==1]
        H={1}
        for g in G:
            if g in H:
                continue
            reps=[1];next=g
            while next not in H:
                reps.append(next);next=R.index(next*g)
            A=R.orbit(A,g,len(reps))
            H={R.index(x*y) for x in H for y in reps}
        assert len(H)==len(G)
    V=R.normal(A)
    assert V.degree()<=0
    return V[0]*pow((R.Q+1)//2,A[1],R.Q)%R.Q


def real_norm(d,A,Q,w=500,t=None,tail=0):
    R=RealRing(d,Q,w)
    B=R.realify(Packet(d,Q).rem(A))
    if t is not None:
        print("conjugation contraction",d,"seconds",round(monotonic()-t,2),flush=True)
    return descend(R,B,t,tail)


def controls():
    from random import Random
    rng=Random(5929)
    c=0
    for d in (3,9,11,21,25,33,49,77,99,121,147,231,539):
        for Q in (fmpz(105),fmpz(23*29*31),fmpz(2**73+1),fmpz(5**2*7**3*11**2)):
            a=fmpz_poly([rng.randrange(-1000,1001) for _ in range(d+3)])
            r=rel_norm(d,a,Q)
            assert real_norm(d,a,Q,w=17)==r, (d,Q)
            z=real_norm(d,a,Q,w=17,tail=77)
            # The two results need not have equal gcd exponents.
            free1,free2=Q,Q
            while (g:=free1.gcd(r))!=1:free1//=g
            while (g:=free2.gcd(z))!=1:free2//=g
            assert free1==free2
            c+=1
    print("real half exact norm controls",c,flush=True)
    from check_ternary_packet_tower import ternary_weight
    h=0
    for d in (5,7,25,49,77):
        for k in (1,2):
            n=d*3**k
            for Q in (fmpz(19*23*29), fmpz(2**61-1)):
                b=ternary_weight(n,d,k,Q)
                assert real_norm(d,b,Q,w=7)==rel_norm(n,original(n,n),Q)
                h+=1
    print("combined ternary-then-real controls",h,flush=True)


if __name__=="__main__":
    if "--controls" in argv:
        controls()
    ds=[int(x) for x in argv[1:] if x not in ("--controls","--conserve","--adaptive","--squared-tail","--diag")]
    if ds:
        Q=chart_modulus()
        for d in ds:
            t=monotonic()
            tail=900 if "--squared-tail" in argv else 0
            if d in (17787,N):
                from check_ternary_packet_tower import ternary_weight
                k=1 if d==17787 else 2
                W=real_norm(5929,ternary_weight(N,5929,k,Q,t),Q,t=t,tail=tail)
            else:
                W=real_norm(d,original(N,d),Q,t=t,tail=tail)
            import resource
            print("real half actual cross",d,"squared-tail" if tail else "exact",Q.gcd(W).bit_length(),round(monotonic()-t,2),
                  "peak KiB",resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,flush=True)
