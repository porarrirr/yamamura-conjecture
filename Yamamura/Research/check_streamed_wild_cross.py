"""Small relative trace vectors for RAM-bounded cross norms."""
from math import gcd
from sys import argv
from time import monotonic
from flint import fmpz, fmpz_poly
from check_frobenius_row_cross_cut import Packet,original,rel_norm,chart_modulus,N


def contraction(d,A,p,Q):
    """Norm over X^p=Y by Newton sums; no degree-d large products."""
    assert d%(p*p)==0 and Q.gcd(p)==1
    base=Packet(d//p,Q)
    zero=fmpz_poly([0]); one=fmpz_poly([1])
    c=A.coeffs()
    seed=[base.rem(fmpz_poly(c[j::p])) for j in range(p)]

    def add(a,b):return base.rem(a+b)
    def neg(a,b):return base.rem(a-b)

    def conv(a,b):
        k=len(a)
        if k==1:
            return [base.mul(a[0],b[0]) if a[0] and b[0] else zero]
        j=k//2
        lo=conv(a[:j],b[:j])
        hi=conv(a[j:],b[j:])
        mid=conv([add(a[i],a[j+i]) for i in range(j)],
                 [add(b[i],b[j+i]) for i in range(j)])
        out=[zero]*(2*k-1)
        for i,v in enumerate(lo):out[i]=v
        for i,v in enumerate(hi):out[i+2*j]=v
        for i,v in enumerate(mid):
            z=neg(neg(v,lo[i]),hi[i])
            out[i+j]=add(out[i+j],z)
        return out

    def ring_mul(a,b):
        a,b=[a+[zero]*(w-p) for a in (a,b)]
        c=conv(a,b)
        return [add(c[i],c[i+p].left_shift(1)) if i+p<len(c) else c[i]
                for i in range(p)]

    def trace_cross(a,b):
        c=base.mul(a[0],b[0]); t=zero
        if a is b:
            for j in range(1,(p+1)//2):t=add(t,base.mul(a[j],b[p-j]))
            t=base.rem(2*t)
        else:
            for j in range(1,p):t=add(t,base.mul(a[j],b[p-j]))
        return base.rem(p*(c+t.left_shift(1)))

    def divide(u,k):
        inv=pow(int(Q%k),-1,k) if k>1 else 0
        return base.rem(fmpz_poly([(v+int((-v*inv)%k)*Q)//k for v in u.coeffs()]))

    w=1<<(p-1).bit_length()
    P=[[one]+[zero]*(p-1),seed]
    for k in range(2,(p+1)//2+1):
        j=k//2
        P.append(ring_mul(P[j],P[k-j]))
    e=[one]
    S=[]
    for k in range(1,p+1):
        j=k//2
        S.append(trace_cross(P[j],P[k-j]))
        acc=zero
        for i in range(1,k+1):
            term=base.mul(e[k-i],S[i-1])
            acc=add(acc,term) if i%2 else neg(acc,term)
        e.append(divide(acc,k))
    return e[p]


def streamed_norm(d,A,Q,t=None):
    if d%9==0:
        # Dedicated cubic determinant saves work in the first 3-layer.
        P=Packet(d//3,Q)
        c=A.coeffs()
        a,b,x=[P.rem(fmpz_poly(c[j::3])) for j in range(3)]
        def cube(v):return P.mul(P.mul(v,v),v)
        Y=P.rem(cube(a)+cube(b).left_shift(1))
        Y=P.rem(Y+cube(x).left_shift(2))
        Y=P.rem(Y-3*P.mul(P.mul(a,b),x).left_shift(1))
        if t is not None:print("cubic norm",d,round(monotonic()-t,2),flush=True)
        return streamed_norm(d//3,Y,Q,t)
    for p in (7,11):
        if d%p**2==0:
            B=contraction(d,A,p,Q)
            if t is not None:print("Newton contraction",d,p,round(monotonic()-t,2),flush=True)
            return streamed_norm(d//p,B,Q,t)
    return rel_norm(d,A,Q)


def controls():
    from random import Random
    rng=Random(4851)
    checks=0
    for d in (49,63,121,147,363,539):
        for Q in (fmpz(19*23*29), fmpz(2**61-1)):
            for j in range(3):
                A=fmpz_poly([rng.randrange(-200,301) for _ in range(d+3)])
                assert streamed_norm(d,A,Q)==rel_norm(d,A,Q), (d,Q,j)
                checks+=1
    print("trace vector norm controls",checks,flush=True)


if __name__=="__main__":
    if "--controls" in argv:
        controls()
    args=[int(s) for s in argv[1:] if s!="--controls"]
    if args:
        Q=chart_modulus()
        for d in args:
            assert N%d==0
            t=monotonic()
            W=streamed_norm(d,original(N,d),Q,t)
            print("streamed cross norm",d,Q.gcd(W).bit_length(),round(monotonic()-t,2),flush=True)
