"""Factor-free with respect to reciprocal roots; trace-factor arithmetic is exact."""
from resource import RUSAGE_SELF, getrusage
from time import monotonic
import warnings

import sympy as sp
from sympy.utilities.exceptions import SymPyDeprecationWarning

Y = sp.symbols("Y")
warnings.filterwarnings("ignore", category=SymPyDeprecationWarning)


def v(x,p,k):
    x=int(x)
    a=0
    while a<k and x%p==0:
        x//=p
        a+=1
    return a


def log_floor(n,p):
    a=0
    while p**(a+1)<=n:
        a+=1
    return a


def spoly(A,p):
    return sp.Poly.from_list(list(reversed(A)),Y,modulus=p)


def asc(P):
    return list(map(int,reversed(P.all_coeffs())))


class Ring:
    """Unramified quotient represented by an arbitrary lift of its residue polynomial."""
    def __init__(self,p,k,monic):
        self.p,self.k,self.mod=p,k,p**k
        assert monic[-1]==1 and len(monic)>1
        self.f=monic
        self.d=len(monic)-1

    def c(self,n):
        return (n%self.mod,)+(0,)*(self.d-1)

    def add(self,a,b):
        return tuple((x+y)%self.mod for x,y in zip(a,b))

    def sub(self,a,b):
        return tuple((x-y)%self.mod for x,y in zip(a,b))

    def scale(self,a,c):
        return tuple((x*c)%self.mod for x in a)

    def mul(self,a,b):
        if self.d==1:
            return ((a[0]*b[0])%self.mod,)
        z=[0]*(2*self.d-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                z[i+j]+=x*y
        for j in range(len(z)-1,self.d-1,-1):
            x=z[j]%self.mod
            for i,h in enumerate(self.f[:-1]):
                z[j-self.d+i]-=x*h
        return tuple(x%self.mod for x in z[:self.d])

    def x(self):
        if self.d==1:
            return self.c(-self.f[0])
        return (0,1)+(0,)*(self.d-2)

    def inv(self,a):
        if self.d==1:
            return (pow(a[0],-1,self.mod),)
        h=asc(sp.invert(spoly(a,self.p),spoly(self.f,self.p)))
        u=tuple(h+[0]*(self.d-len(h)))
        i=1
        while i<self.k:
            u=self.mul(u,self.sub(self.c(2),self.mul(a,u)))
            i*=2
        assert self.mul(a,u)==self.c(1)
        return u

    def val(self,a):
        return min(v(x,self.p,self.k) for x in a)

    def trunc(self,a,k):
        return tuple(x%self.p**k for x in a)


def trace_eval(R,z,m):
    # Independent derivative via differentiating the trace recurrence.
    T0,T=R.c(2),z
    D0,D=R.c(0),R.c(1)
    E0,E=R.c(0),R.c(0)
    S,DS,ES=R.c(1),R.c(0),R.c(0)
    for _ in range(1,m+1):
        S,DS,ES=R.add(S,T),R.add(DS,D),R.add(ES,E)
        E0,E=E,R.sub(R.add(R.scale(D,2),R.mul(z,E)),E0)
        T0,T=T,R.sub(R.mul(z,T),T0)
        D0,D=D,R.sub(R.add(T0,R.mul(z,D)),D0)
    return S,DS,ES


def trace_poly(m,p):
    T0,T=[2],[0,1]
    S=[1]+[0]*m
    for _ in range(1,m+1):
        for i,x in enumerate(T):
            S[i]=(S[i]+x)%p
        nxt=[0]+T
        for i,x in enumerate(T0):
            nxt[i]=(nxt[i]-x)%p
        T0,T=T,nxt
    return S


def pair(n,R,z,jet=False):
    p=R.p; a=log_floor(n,p)
    A=B=DA=DB=R.c(0)
    for j in range(n,-1,-1):
        r=v(j,p,a+1) if j else 0
        c=p**(a-r)*pow(j//p**r,-1,R.mod) if j else p**a
        if jet:
            DA,DB=R.scale(DB,-1),R.add(R.add(DA,B),R.mul(z,DB))
        A,B=R.sub(R.c(c),B),R.add(A,R.mul(z,B))
    V=R.add(R.add(R.mul(A,A),R.mul(B,B)),R.mul(z,R.mul(A,B)))
    if not jet:
        return A,B,V,R.sub(A,B)
    for _ in range((n+1)//2):
        DA,DB=R.add(R.add(A,R.mul(z,DA)),DB),R.scale(DA,-1)
        A,B=R.add(R.mul(z,A),B),R.scale(A,-1)
    return V,R.scale(B,-1),R.scale(DB,-1)


def alpha_lift(n,R,z):
    a=z; prec=1
    while prec<R.k:
        S,D,_=trace_eval(R,a,(n-1)//2)
        a=R.sub(a,R.mul(S,R.inv(D)))
        prec*=2
    assert trace_eval(R,a,(n-1)//2)[0]==R.c(0)
    return a


def corrections(n,R,z):
    p=R.p; a=log_floor(n,p)
    A0,B0,B,W=pair(n,R,z)
    S,D,E=trace_eval(R,z,(n-1)//2)
    dx=R.mul(S,R.inv(D))
    den=R.scale(R.sub(R.mul(z,z),R.c(4)),2)
    quad=R.scale(R.mul(R.mul(R.mul(dx,dx),W),R.inv(den)),n*p**a)
    corr=quad
    if p==3:
        Bcheck,L,DL=pair(n,R,z,jet=True)
        assert Bcheck==B
        # (Δ³)/3 = 9 (Δ/3)³, computed integrally.
        assert all(x%3==0 for x in dx)
        dx3=tuple(x//3 for x in dx)
        dc=R.scale(R.mul(R.mul(dx3,dx3),dx3),9)
        c3=R.add(R.mul(D,DL),R.scale(R.mul(E,L),pow(2,-1,R.mod)))
        corr=R.add(quad,R.scale(R.mul(dc,c3),p**a))
    return A0,B0,B,quad,corr


def unlifted(n,R,z):
    # This witness solver never lifts the trace root or the factor of S.
    a=log_floor(n,R.p)
    A0,B0,B,quad,corr=corrections(n,R,z)
    lo=min(R.val(A0),R.val(B0),a+2)
    if R.val(B)<min(R.k,a+2+lo):
        V,d=B,R.val(B)
    else:
        V=R.sub(B,corr)
        d=R.val(V)
        if d>=min(R.k,a+3):
            return None
    return (lo,d,R.trunc(V,d+1))


def point_check(n,p,fac,offset):
    a=log_floor(n,p); k=a+5
    R=Ring(p,k,fac)
    z=R.add(R.x(),R.c(offset*p))
    alpha=alpha_lift(n,R,z)
    Aa,Ba,H,W0=pair(n,R,alpha)
    A0,B0,B,quad,corr=corrections(n,R,z)
    diff=R.val(R.sub(H,B))
    lo=min(R.val(W0),R.val(H)//2)
    lo0=min(R.val(Aa),R.val(Ba))
    assert lo==lo0 or R.val(H)==R.k
    assert min(R.val(A0),R.val(B0),a+2)==min(lo0,a+2)
    assert diff >= a+2+min(lo0,a+2) or diff==k
    assert R.trunc(H,a+2)==R.trunc(B,a+2)
    cubic_failed=(p==3 and R.trunc(H,a+3)!=R.trunc(R.sub(B,quad),a+3))
    assert R.trunc(H,a+3)==R.trunc(R.sub(B,corr),a+3)
    return R,alpha,H,W0,diff,corr,B,cubic_failed,min(R.val(A0),R.val(B0),a+2)


def stationary_gcd(n,p):
    # An independent calculation in the original X coordinate.
    g=spoly([1]*n,p)
    F=spoly([1]+[pow(i,-1,p) for i in range(1,n+1)],p)
    return g.gcd(F)


def whole(n,p):
    assert n%2 and n%p and sp.isprime(p)
    a=log_floor(n,p)
    S=spoly(trace_poly((n-1)//2,p),p)
    unit=1; tot=0; mut=[]
    for f,e in sp.factor_list(S)[1]:
        assert e==1
        R=Ring(p,a+5,asc(f))
        out=unlifted(n,R,R.add(R.x(),R.c(p)))
        if out is None:
            raise ValueError("deeper trace place requires more precision")
        r,d,C=out
        rootunit=[x//p**d for x in C]
        unit=unit*int(f.resultant(spoly(rootunit,p)))%p
        tot+=d*f.degree()
        if d:
            mut.append((f.degree(),r,d-r))
    return tot,unit,mut


def norm_poly(coeff,p):
    b=len(coeff)-1
    P=[sum(x*x for x in coeff)%p]+[0]*b
    T0,T=[2],[0,1]
    for k in range(1,b+1):
        w=sum(coeff[i]*coeff[i+k] for i in range(b+1-k))%p
        for j,c in enumerate(T):
            P[j]=(P[j]+w*c)%p
        nxt=[0]+T
        for i,c in enumerate(T0):
            nxt[i]=(nxt[i]-c)%p
        T0,T=T,nxt
    return spoly(P,p)


def tame_trace_rem(m,p,F):
    # S_m modulo a small monic polynomial by logarithmic matrix powering.
    f=asc(F.monic())
    R=Ring(p,1,f); x=R.x(); zero=R.c(0); one=R.c(1); neg=R.c(-1)
    M=((x,neg,zero),(one,zero,zero),(one,zero,one))
    I=((one,zero,zero),(zero,one,zero),(zero,zero,one))
    def matrix_mul(A,B):
        return tuple(tuple(R.add(R.add(R.mul(A[i][0],B[0][j]),R.mul(A[i][1],B[1][j])),
                                 R.mul(A[i][2],B[2][j])) for j in range(3)) for i in range(3))
    while m:
        if m%2:
            I=matrix_mul(I,M)
        M=matrix_mul(M,M)
        m//=2
    return spoly(R.add(R.add(R.mul(I[2][0],x),R.scale(I[2][1],2)),I[2][2]),p)


def leading_whole(n,p):
    """Factor only the leading-band singular trace gcd, never all of S."""
    a=log_floor(n,p); b=n//p**a; m=(n-1)//2
    assert n%p and n%2
    small=norm_poly([0]+[pow(i,-1,p) for i in range(1,b+1)],p)
    if small.degree()==0:
        return 0,pow(int(small.nth(0))%p,m,p),[]
    active=tame_trace_rem(m,p,small).gcd(small)
    assert active.degree()<=b-1
    Qrem=tame_trace_rem(m,p,active*small).exquo(active)
    qdeg=m-active.degree()
    # resultant(Q,small) from Q mod small, preserving the degree-loss factor.
    unit=(int(small.resultant(Qrem))*
          pow(int(small.LC())%p,qdeg-Qrem.degree(),p)*(-1)**(qdeg*small.degree()))%p
    assert unit !=0
    tot=0; hist=[]
    for f,e in sp.factor_list(active)[1]:
        assert e==1
        R=Ring(p,a+5,asc(f))
        z=R.add(R.x(),R.c(p))
        out=unlifted(n,R,z)
        if out is None:
            raise ValueError("deeper active trace factor requires more precision")
        r,d,C=out
        assert d>0
        Z=[x//p**d for x in C]
        unit=unit*int(f.resultant(spoly(Z,p)))%p
        tot+=d*f.degree()
        hist.append((f.degree(),r,d-r))
    return tot,unit,hist


def original_whole(n,p):
    # Independent X-coordinate regular resultant and actual Hensel root evaluation.
    a=log_floor(n,p)
    F=spoly([0]+[pow(i,-1,p) for i in range(1,n//p**a+1)],p)
    def geo_rem(poly):
        R=Ring(p,1,asc(poly.monic()))
        prod,geo=R.c(1),R.c(0)
        block,blocksum=R.x(),R.c(1)
        k=n
        while k:
            if k%2:
                geo=R.add(geo,R.mul(prod,blocksum))
                prod=R.mul(prod,block)
            blocksum=R.add(blocksum,R.mul(block,blocksum))
            block=R.mul(block,block)
            k//=2
        return spoly(geo,p)
    D=geo_rem(F).gcd(F)
    r=geo_rem(F*D).exquo(D)
    deg=n-1-D.degree()
    unit=(int(F.resultant(r))*pow(int(F.LC())%p,deg-r.degree(),p)*
          (-1)**(deg*F.degree()))%p
    val=0
    def power(R,z,n):
        A=R.c(1)
        while n:
            if n%2:
                A=R.mul(A,z)
            z=R.mul(z,z)
            n//=2
        return A
    for f,e in sp.factor_list(D)[1]:
        assert e==1
        R=Ring(p,a+5,asc(f))
        z=R.x()
        for _ in range(R.k.bit_length()):
            err=R.sub(power(R,z,n),R.c(1))
            der=R.scale(power(R,z,n-1),n)
            z=R.sub(z,R.mul(err,R.inv(der)))
        assert power(R,z,n)==R.c(1)
        A=R.c(0)
        for j in range(n,-1,-1):
            r=v(j,p,a+1) if j else 0
            c=p**(a-r)*pow(j//p**r,-1,R.mod) if j else p**a
            A=R.add(R.mul(A,z),R.c(c))
        vd=R.val(A)
        assert vd<R.k
        unit=unit*int(f.resultant(spoly([x//p**vd for x in R.trunc(A,vd+1)],p)))%p
        val+=vd*f.degree()
    return val,unit

def controls():
    # Actual reciprocal double root in a nonsplit quadratic: x²+11x+1.
    n,p=21,41
    assert stationary_gcd(n,p)==spoly([1,11,1],p)
    assert pow((11**2-4)%p,(p-1)//2,p)==p-1
    t=whole(n,p)
    assert t[0]==2 and t[2]==[(1,1,1)]
    R,al,H,W,diff,corr,B,old_bad,r=point_check(n,p,[11,1],1)
    assert R.val(H)==2 and R.val(W)>=1 and diff>=3
    print("reciprocal double",n,p,t,"arbitrary-representative difference",diff)

    # Same total depth, different geometry: two separate reciprocal fibres.
    t=whole(25,31)
    assert t==(2,29,[(1,0,1),(1,0,1)])
    s=stationary_gcd(25,31)
    assert s==spoly([8,-6,1],31) and pow(29,15,31)==30
    print("strict Q3 one-sided fibres",25,31,t)
    # Characteristic 3 is not a theoretical exception only: this degree-two
    # trace fibre actually needs the cubic term for the claimed precision.
    R,al,H,W,diff,corr,B,old_bad,r=point_check(25,3,[-1,1,1],1)
    z=R.add(R.x(),R.c(3))
    *_,quad,corr=corrections(25,R,z)
    assert old_bad and R.trunc(R.sub(B,quad),5)==(197,71)
    assert R.trunc(H,5)==R.trunc(R.sub(B,corr),5)==(197,152)
    assert whole(25,3)==(0,1,[])
    print("strict Q3 p=3 cubic correction",25,(197,71),(197,152))

    # Below-degree normalized first and second jets, including a true gain.
    for n,p,wanted,diff0 in ((441,13,0,4),(117**2,11,2,6)):
        R,al,H,W,diff,corr,B,old_bad,r=point_check(n,p,[1,1],1)
        a=log_floor(n,p)
        assert al==R.c(-1) and R.val(H)==wanted and diff==diff0
        if wanted:
            assert min(R.val(W),R.val(H)//2)==1
        else:
            assert R.val(corr)==a+2
        assert 6*2**(n.bit_length()-1)<=4*n<7*2**(n.bit_length()-1)
        print("strict Q3 tame",n,p,"a",a,"depth",wanted,"representative difference",diff)

    # An above-degree actual nonzero curvature mod p² with known depth one.
    n,p,x=841,9281,4267
    y=(x+pow(x,-1,p))%p
    R,al,H,W,diff,corr,B,old_bad,r=point_check(n,p,[-y,1],1)
    assert R.val(H)==1 and R.val(W)==0
    print("above-degree one-sided",n,p,"trace residue",y,"normalized trace unit",H[0]//p%p)
    for n,p in ((25,3),(49,5),(49,19)):
        assert leading_whole(n,p)==whole(n,p)
    full=leading_whole(117**2,11)
    assert full==(2,2,[(1,1,1)]) and full[:2]==original_whole(117**2,11)
    assert pow(2,5,11)==10
    print("117^2 p11 whole class via leading trace:",full,flush=True)


def independent_ledger():
    tests=0; p3=[]
    for n in range(5,62,2):
        for p in (3,5,7,11,13,17,19,23,29,31):
            if n%p==0:
                continue
            S=spoly(trace_poly((n-1)//2,p),p)
            facs=sp.factor_list(S)[1]
            for f,e in facs:
                assert e==1
                if f.degree()>4:
                    continue
                for h in (0,1):
                    R,al,H,W,diff,corr,B,old_bad,r=point_check(n,p,asc(f),h)
                    if old_bad:
                        p3.append((n,asc(f),h))
                    tests+=1
    # Do not infer the p≥5 single-curvature correction in characteristic 3.
    assert p3
    print("independent algebraic trace checks",tests,"p=3 quadratic-only failures",len(p3),p3[0])


if __name__=="__main__":
    start=monotonic()
    controls()
    independent_ledger()
    print("PASS",round(monotonic()-start,2),"s",getrusage(RUSAGE_SELF).ru_maxrss,"KiB")
