"""Exact paired Lagrange precision, extending the local ring of PR #654."""
from resource import RUSAGE_SELF, getrusage
from time import monotonic
from math import lcm
import warnings

import sympy as sp
from sympy.utilities.exceptions import SymPyDeprecationWarning
warnings.filterwarnings("ignore", category=SymPyDeprecationWarning)

Y = sp.symbols("Y")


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


def pair(n,R,z,shift=0):
    p=R.p; a=log_floor(n,p)
    A=B=R.c(0)
    for j in range(n,-1,-1):
        r=v(j,p,a+1) if j else 0
        c=p**(a-r)*pow(j//p**r,-1,R.mod) if j else p**a+shift
        A,B=R.sub(R.c(c),B),R.add(A,R.mul(z,B))
    V=R.add(R.add(R.mul(A,A),R.mul(B,B)),R.mul(z,R.mul(A,B)))
    return V


def alpha_lift(n,R,z):
    a=z; prec=1
    while prec<R.k:
        S,D,_=trace_eval(R,a,(n-1)//2)
        a=R.sub(a,R.mul(S,R.inv(D)))
        prec*=2
    assert trace_eval(R,a,(n-1)//2)[0]==R.c(0)
    return a


def vp(x,p):
    if x==0:
        raise ValueError("expected nonzero integer")
    r=0
    while x%p==0:
        x//=p
        r+=1
    return r


def power(R,x,j):
    A=R.c(1)
    while j:
        if j%2:
            A=R.mul(A,x)
        x=R.mul(x,x)
        j//=2
    return A


def jet_data(n,R,z,D,shift=0):
    """S(z+U) and K(z+U); polynomial arithmetic truncated at U^D."""
    zero=R.c(0)
    def con(c):
        return [R.c(c)]+[zero]*(D-1)
    def add(a,b):
        return [R.add(x,y) for x,y in zip(a,b)]
    def sub(a,b):
        return [R.sub(x,y) for x,y in zip(a,b)]
    def lin(A):
        return [R.mul(z,A[0])]+[R.add(R.mul(z,A[i]),A[i-1]) for i in range(1,D)]
    T0,T=[R.c(2)]+[zero]*(D-1),[z,R.c(1)]+[zero]*(D-2)
    S=con(1)
    for _ in range((n-1)//2):
        S=add(S,T)
        T0,T=T,sub(lin(T),T0)
    A=B=con(0)
    p=R.p; a=log_floor(n,p)
    for j in range(n,-1,-1):
        r=v(j,p,a+1) if j else 0
        c=p**(a-r)*pow(j//p**r,-1,R.mod) if j else p**a+shift
        A,B=sub(con(c),B),add(A,lin(B))
    P0=pair(n,R,z,shift)
    for _ in range((n+1)//2):
        A,B=add(lin(A),B),sub(con(0),A)
    return P0,S,sub(con(0),B)


def paired_reversion(n,R,z,shift=0,boundary=False,data=None):
    """Return the exact torsion pair, with either integral cutoff or weighted cutoff."""
    p=R.p
    a=log_floor(n,p)
    if data is None:
        P0=pair(n,R,z,shift)
        s=trace_eval(R,z,(n-1)//2)[0]
        calc=lambda D:jet_data(n,R,z,D,shift)
    else:
        P0,s=at(data[0],R,z),at(data[1],R,z)
        calc=lambda D:(P0,polyjet(data[1],R,z,D),polyjet(data[2],R,z,D))
    if R.k<=a+2:
        return P0, []
    h=R.val(s)
    assert h>=1
    if h==R.k or a+2*h>=R.k:
        return P0,[]
    M=R.k-a
    Kcut=(R.k-1)//h
    maxj=Kcut if boundary else 2*M
    J=[j for j in range(2,maxj+1) if a+j*h-vp(j*(j-1),p)<R.k]
    needs_boundary=(boundary and a+(Kcut+1)*h-vp(Kcut,p)<R.k)
    if not J and not needs_boundary:
        return P0,[]
    D=Kcut+1 if needs_boundary else max(J)
    P0,S,K=calc(D)
    assert S[0]==s
    den=S[1:]
    inv=[R.inv(den[0])]
    for i in range(1,D-1):
        c=R.c(0)
        for j in range(1,i+1):
            c=R.add(c,R.mul(den[j],inv[i-j]))
        inv.append(R.scale(R.mul(inv[0],c),-1))
    C=[R.c(1)]+[R.c(0)]*(D-2)
    minusunit=tuple((-x//p**h)%R.mod for x in s)
    assert R.scale(minusunit,p**h)==R.scale(s,-1)
    want=set(J); terms=[]
    for j in range(2,D+1):
        C1=[]
        for i in range(D-1):
            c=R.c(0)
            for l in range(i+1):
                c=R.add(c,R.mul(C[l],inv[i-l]))
            C1.append(c)
        C=C1
        terminal=needs_boundary and j==Kcut+1
        if j not in want and not terminal:
            continue
        b=R.c(0)
        for i in range(j-1):
            b=R.add(b,R.mul(C[i],K[j-2-i]))
        den_j=Kcut if terminal else j*(j-1)
        k=vp(den_j,p)
        unit=den_j//p**k
        c=-p**(a+j*h-k)*pow(unit,-1,R.mod)
        term=R.scale(R.mul(power(R,minusunit,j),b),c)
        P0=R.add(P0,term)
        terms.append((-j if terminal else j,term))
    return P0,terms


def checked(n,p,k,fac,offset=1,shift=0):
    R=Ring(p,k,fac); z=R.add(R.x(),R.c(offset*p))
    ans,terms=paired_reversion(n,R,z,shift)
    direct=pair(n,R,alpha_lift(n,R,z),shift)
    grouped,_=paired_reversion(n,R,z,shift,boundary=True)
    assert ans==direct==grouped
    return R,ans,terms


def at(poly,R,z):
    a=R.c(0)
    for b in reversed(poly):
        a=R.add(R.mul(a,z),R.c(b))
    return a


def polyjet(poly,R,z,D):
    A=[R.c(0)]*D
    for b in reversed(poly):
        A=[R.add(R.mul(z,A[0]),R.c(b))]+[
            R.add(R.mul(z,A[i]),A[i-1]) for i in range(1,D)]
    return A


def binomial_data(n,t):
    """Exact integer resultant and divided derivative for X^t − Y fibres."""
    X=sp.symbols("X")
    assert n%t==0
    q=n//t
    L=lcm(*range(1,n+1))
    H=L+sum((L//j)*X**(j%t)*Y**(j//t) for j in range(1,n+1))
    P=sp.Poly(sp.resultant(X**t-Y,H,X),Y,domain=sp.ZZ)
    S=sp.Poly(sum(Y**j for j in range(q)),Y,domain=sp.ZZ)
    C=(t*P.diff()).exquo(S)
    K=C.exquo_ground(L)
    assert L*S*K==t*P.diff()
    return L,asc(P),asc(S),asc(K)


def binomial_controls():
    tests=0; genuine=[]
    for n,t in ((9,3),(15,3),(15,5),(21,3),(21,7),(25,5),(45,3),(45,5),(49,7)):
        L,P,S,K=binomial_data(n,t)
        assert len(P)==n+1
        for p in (3,5,7,11,13,17,31,41):
            if n%p==0:
                continue
            a=log_floor(n,p)
            a0=vp(L,p)
            assert a==a0
            fS=spoly(S,p)
            for f,e in sp.factor_list(fS)[1]:
                assert e==1
                if f.degree()>4:
                    continue
                R=Ring(p,a+7,asc(f))
                inv=pow(L//p**a,-1,R.mod)
                A=[c*pow(inv,t,R.mod)%R.mod for c in P]
                Z=[c*pow(inv,t-1,R.mod)*pow(t,-1,R.mod)%R.mod for c in K]
                assert all(i*A[i]%R.mod == p**a*sum(
                    S[j]*Z[i-1-j] for j in range(len(S)) if 0<=i-1-j<len(Z))%R.mod
                    for i in range(1,len(A)))
                z=R.add(R.x(),R.c(p)); az=z
                DS=[i*S[i] for i in range(1,len(S))]
                for _ in range(R.k.bit_length()):
                    az=R.sub(az,R.mul(at(S,R,az),R.inv(at(DS,R,az))))
                assert at(S,R,az)==R.c(0)
                expected=at(A,R,az)
                out,_=paired_reversion(n,R,z,data=(A,S,Z))
                chk,_=paired_reversion(n,R,z,boundary=True,data=(A,S,Z))
                assert expected==out==chk
                tests+=1
                depth=R.val(expected)
                if depth and depth<R.k:
                    genuine.append((n,t,p,f.degree(),depth))
    assert (21,3,41,2,1) in genuine
    print(tests,"actual binomial fibres; known nonsplit n21/t3/p41 yields lower residue degree 2 and depth 1")

def controls():
    # Characteristic 3: explicit actual ninth-index resonance, not just degree 3.
    any_resonance=[]
    for n,p,k,f in ((25,3,10,[-1,1,1]),(49,3,11,[-1,1,1,1]),
                    (441,13,12,[1,1]),(117**2,11,12,[1,1]),
                    (21,41,8,[11,1]),(25,31,8,[-18,1])):
        R,ans,terms=checked(n,p,k,f)
        nz=[j for j,t in terms if any(t)]
        a=log_floor(n,p); M=k-a
        dropped=[(j,t) for j,t in terms if j>=M and any(t)]
        print("actual",n,p,k,"value",ans,"nonzero indices",nz,"beyond nominal",dropped,flush=True)
        any_resonance.extend((n,p,k,j) for j,t in dropped)
    assert any_resonance==[(25,3,10,9)]
    print("Actual high-index terms:",any_resonance)
    R,ans,terms=checked(25,3,10,[-1,1,1])
    assert ans==(16235,58715) and dict(terms)[9]==(19683,0)
    assert R.sub(ans,dict(terms)[9])==(55601,58715)
    for k in range(20,37):
        R=Ring(3,k,[-1,1,1]); z=R.add(R.x(),R.c(3))
        g,ts=paired_reversion(25,R,z,boundary=True)
        assert g==paired_reversion(25,R,z)[0]
        assert g==pair(25,R,alpha_lift(25,R,z))
        if any(j<0 and any(c) for j,c in ts):
            print("nonzero grouped terminal",k,[t for t in ts if t[0]<0],flush=True)

    # A separate integral polynomial control where the single boundary term
    # is essential; this is NOT an actual truncated-log polynomial.
    R=Ring(3,10,[0,1]); z=R.c(3)
    data=([0]*10+[1],[0,1],[0]*8+[10]) # P=Y^10, S=Y, K=10Y^8.
    ans,terms=paired_reversion(1,R,z,data=data,boundary=True)
    assert ans==R.c(0) and dict(terms)[-10]==R.c(52488)
    assert R.sub(ans,dict(terms)[-10])==R.c(6561)
    assert paired_reversion(1,R,z,data=data)[0]==ans
    print("integral synthetic boundary: omitting the terminal term would leave 6561 mod 59049")

    # Create a controlled deep regression by changing ONLY the constant in
    # the actual n=25 polynomial. This is not a Yamamura witness.
    n,p,k,x=25,31,9,2
    mod=p**k
    xt=pow(x,p**(k-1),mod)
    assert pow(xt,n,mod)==1
    ft=(1+sum(pow(xt,j,mod)*pow(j,-1,mod) for j in range(1,n+1)))%mod
    shift=(p**6-ft)%mod
    y=(x+pow(x,-1,p))%p
    R,ans,terms=checked(n,p,k,[-y,1],1,shift)
    assert R.val(ans)==6
    y1=(xt+pow(xt,-1,mod))%mod
    assert trace_eval(R,R.c(y1),(n-1)//2)[0]==R.c(0)
    assert ans==pair(n,R,R.c(y1),shift)
    print("shifted control n=25,p31: intentional depth six, unit",ans[0]//p**6%p)


def ledger():
    cnt=0
    for n in range(5,40,2):
        for p in (3,5,7,11,13,17):
            if n%p==0:
                continue
            S=spoly(trace_poly((n-1)//2,p),p)
            for f,e in sp.factor_list(S)[1]:
                assert e==1
                if f.degree()>3:
                    continue
                for k in (log_floor(n,p)+3,log_floor(n,p)+7):
                    checked(n,p,k,asc(f),offset=1)
                    cnt+=1
    print(cnt,"independently lifted trace ledgers")


if __name__=="__main__":
    t=monotonic()
    controls()
    ledger()
    binomial_controls()
    print("PASS",round(monotonic()-t,2),"s",getrusage(RUSAGE_SELF).ru_maxrss,"KiB")
